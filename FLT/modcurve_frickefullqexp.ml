(* ========================================================================== *)
(* The full Fricke involution of X0(l) on q-expansions: if F is               *)
(* Gamma0(l)-invariant with q-expansion f at the cusp infinity and g (in      *)
(* q^(1/l)) at the cusp 0, and f lies in the full function field of X0(l),   *)
(* then the full Fricke involution sends f to g.                             *)
(*                                                                            *)
(* As in FLT/modcurve_mazurff.ml and FLT/modcurve_jqfield.ml:                *)
(* fricke_involution_full l acts on x0_function_field_full rational_field l, *)
(* a subfield of laurent_field rational_field; the q-expansion sums are      *)
(* family_sums of the coefficients times nome; the proof transports the      *)
(* interpolation data of MEM_X0_FUNCTION_FIELD_OF_DATA through a Fricke      *)
(* automorphism.                                                             *)
(*                                                                            *)
(* One general lemma (POLY_INTERP_DEG_LE) and helpers of the main theorem,   *)
(* no new definitions, overloads or infix. Numeral priority: real, pinned    *)
(* after the needs; prioritize_real at the end, then the interface is        *)
(* restored.                                                                 *)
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
needs "100/perfect.ml";;
needs "Elliptic/diophantine.ml";;
needs "Elliptic/nfdioph.ml";;
needs "Elliptic/nfheight.ml";;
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
needs "Elliptic/descent2.ml";;
needs "Elliptic/posdef.ml";;
needs "Elliptic/descent3.ml";;
needs "Elliptic/ecrank.ml";;
needs "Elliptic/ectorsion.ml";;
needs "Elliptic/mordellweil.ml";;
needs "Elliptic/nfmw.ml";;
needs "Elliptic/nfcanheight.ml";;
needs "Elliptic/edsval.ml";;
needs "Elliptic/frey.ml";;
needs "Elliptic/minimal.ml";;
needs "Elliptic/mordell3.ml";;
needs "Elliptic/sylvester.ml";;
needs "Elliptic/kodaira.ml";;
needs "Elliptic/nfreduce.ml";;
needs "Algebra/powseries.ml";;
needs "Elliptic/formalgroup.ml";;
needs "Elliptic/ectatepar.ml";;
needs "Elliptic/ecaddlaws.ml";;
needs "Elliptic/ectateseries.ml";;
needs "FLT/modcurve_jqfield.ml";;
needs "FLT/modcurve_frickefullprime.ml";;
needs "FLT/modcurve_cosetconjc.ml";;

let modcurve_frickefullqexp_saved_interface = !the_interface;;

prioritize_real();;

(* -------------------------------------------------------------------------- *)
(* General lemma: a Lagrange-form interpolation sum over a finite index set  *)
(* k with CARD k <= n + 1 has degree at most n.                              *)
(* -------------------------------------------------------------------------- *)
let POLY_INTERP_DEG_LE = prove
 (`!(r:A ring) (k:K->bool) (H:K->A) (Y:K->A) n.
        FINITE k /\ CARD k <= n + 1 /\
        (!i. i IN k ==> H i IN ring_carrier r /\ Y i IN ring_carrier r)
        ==> poly_deg r
              (ring_sum (poly_ring r (:1)) k
                (\i. ring_mul (poly_ring r (:1)) (poly_const r (H i))
                       (ring_product (poly_ring r (:1)) (k DELETE i)
                          (\m. poly_sub r (poly_var r one)
                                 (poly_const r (Y m)))))) <= n`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC POLY_DEG_RING_SUM_LE THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[RING_PRODUCT; POLY_CONST];
    ALL_TAC] THEN
  REWRITE_TAC[POLY_RING_CLAUSES] THEN
  MATCH_MP_TAC LE_TRANS THEN
  EXISTS_TAC
   `poly_deg r (poly_const r ((H:K->A) i):(1->num)->A) +
    poly_deg r (ring_product (poly_ring r (:1)) (k DELETE (i:K))
                  (\m. poly_sub r (poly_var r one)
                         (poly_const r ((Y:K->A) m))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC POLY_DEG_MUL_LE THEN
    ASM_SIMP_TAC[RING_POLYNOMIAL_CONST] THEN
    MP_TAC(ISPECL [`poly_ring (r:A ring) (:1)`; `k DELETE (i:K)`;
                   `\m. poly_sub r (poly_var r one)
                          (poly_const r ((Y:K->A) m))`] RING_PRODUCT) THEN
    SIMP_TAC[POLY_RING_CLAUSES; IN_ELIM_THM];
    REWRITE_TAC[POLY_DEG_CONST; ADD_CLAUSES] THEN MATCH_MP_TAC LE_TRANS THEN
    EXISTS_TAC `CARD(k DELETE (i:K))` THEN CONJ_TAC THENL
     [MATCH_MP_TAC POLY_DEG_RING_PRODUCT_X_MINUS_LE THEN
      ASM_SIMP_TAC[FINITE_DELETE; IN_DELETE];
      ASM_SIMP_TAC[CARD_DELETE] THEN ASM_ARITH_TAC]]);;

(* -------------------------------------------------------------------------- *)
(* Helper: a Fricke automorphism s of the full function field of X0(l) in its *)
(* Galois group over Q acts on Q[jq] as the q-expansion map laurent_qexpand   *)
(* rational_field l.                                                          *)
(* -------------------------------------------------------------------------- *)
let FRICKE_AUT_FULL_ADJOIN_JQ_QEXPAND = prove
 (`!l s e.
        ~(l = 0) /\
        s IN group_carrier
              (galois_group
                (rational_field,x0_function_field_full rational_field l)
                (laurent_const rational_field)) /\
        is_fricke_aut_full l s /\
        e IN ring_carrier
               (subring_generated (laurent_field rational_field)
                  (modular_jq rational_field INSERT
                   IMAGE (laurent_const rational_field)
                         (ring_carrier rational_field)))
        ==> s e = laurent_qexpand rational_field l e`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_GALOIS_GROUP; is_fricke_aut_full] THEN
  STRIP_TAC THEN MP_TAC FIELD_RATIONAL_FIELD THEN DISCH_TAC THEN
  ABBREV_TAC
   `S0 = modular_jq rational_field INSERT
         IMAGE (laurent_const rational_field)
               (ring_carrier rational_field)` THEN
  SUBGOAL_THEN
   `S0 SUBSET ring_carrier(x0_function_field_full rational_field l)`
  ASSUME_TAC THENL
   [EXPAND_TAC "S0" THEN
    REWRITE_TAC[INSERT_SUBSET; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[X0_FULL_MODULAR_JQ] THEN X_GEN_TAC `r:real` THEN
    DISCH_TAC THEN REWRITE_TAC[x0_function_field_full] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
    ASM_SIMP_TAC[LAURENT_CONST; IN_UNION; FUN_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `subring_generated (x0_function_field_full rational_field l) S0 =
    subring_generated (laurent_field rational_field) S0`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `l:num`] X0_FULL_SUBRING_GENERATED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
      GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [GSYM th]) THEN
    MATCH_MP_TAC SUBRING_GENERATED_IDEMPOT_GEN THEN
    ASM_SIMP_TAC[X0_FULL_SUBRING_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`s:(((1->num)->real)#((1->num)->real)->bool)->
       (((1->num)->real)#((1->num)->real)->bool)`;
    `laurent_qexpand rational_field l`;
    `x0_function_field_full rational_field l`;
    `laurent_field rational_field`;
    `S0:(((1->num)->real)#((1->num)->real)->bool)->bool`]
   RING_HOMOMORPHISMS_EQ_FROM_SUBRING_GENERATED) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ALL_TAC; DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`x0_function_field_full rational_field l`;
      `laurent_field rational_field`;
      `ring_carrier(x0_function_field_full rational_field l)`;
      `s:(((1->num)->real)#((1->num)->real)->bool)->
         (((1->num)->real)#((1->num)->real)->bool)`]
     RING_HOMOMORPHISM_INTO_SUBRING_EQ) THEN
    ASM_SIMP_TAC[X0_FULL_SUBRING_GENERATED] THEN
    ANTS_TAC THENL [ASM_MESON_TAC[X0_FULL_SUBFIELD; subfield_of]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN ANTS_TAC THENL
     [MATCH_MP_TAC RING_ISOMORPHISM_IMP_HOMOMORPHISM THEN
      ASM_REWRITE_TAC[GSYM ring_automorphism];
      SIMP_TAC[]];
    MP_TAC(ISPECL [`rational_field`; `l:num`] X0_FULL_SUBRING_GENERATED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBRING_GENERATED THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND];
    EXPAND_TAC "S0" THEN REWRITE_TAC[IN_INSERT; IN_IMAGE] THEN
    X_GEN_TAC `x:((1->num)->real)#((1->num)->real)->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
     [FIRST_X_ASSUM(MP_TAC o SPECL [`1`; `l:num`]) THEN
      ASM_SIMP_TAC[MULT_CLAUSES; ARITH_EQ; LAURENT_QEXPAND_1; MODULAR_JQ];
      ASM_SIMP_TAC[LAURENT_QEXPAND_CONST]]]);;

(* -------------------------------------------------------------------------- *)
(* Helper: under the hypotheses of MEM_X0_FUNCTION_FIELD_OF_DATA the          *)
(* coefficients of the q-slot interpolation polynomial come from elements e n *)
(* of Q[jq], whose level-one q-expansion sums are the coefficients of the     *)
(* complex coset interpolation polynomial.                                    *)
(* -------------------------------------------------------------------------- *)
let MODULAR_QSLOTS_INTERP_DATA = prove
 (`!(k:A ring) (h:real->A) (sg:A->complex) l c f g
    (FF:complex->complex).
        field k /\ ring_homomorphism(rational_field,k) h /\ prime l /\
        c IN ring_carrier k /\ ring_order k c = l /\
        (!x. x IN ring_carrier k /\
             (!s. ring_automorphism k s /\
                  (!r. r IN ring_carrier rational_field ==> s(h r) = h r)
                  ==> s x = x)
             ==> ?r. r IN ring_carrier rational_field /\ h r = x) /\
        ring_homomorphism(k,complex_ring) sg /\
        (!r. r IN ring_carrier rational_field ==> sg(h r) = Cx r) /\
        sg c = cexp(Cx(&2) * Cx pi * ii / Cx(&l)) /\
        f IN ring_carrier(laurent_field rational_field) /\
        g IN ring_carrier(laurent_field rational_field) /\
        (!z. z IN upper_halfplane
             ==> ((\m:int. Cx(laurent_coeff rational_field m f) *
                           nome (&1) (Cx(real_of_int m) * z))
                  family_sums (FF z)) (:int)) /\
        (!z. z IN upper_halfplane
             ==> ((\m:int. Cx(laurent_coeff rational_field m g) *
                           nome (&l) (Cx(real_of_int m) * z))
                  family_sums (FF(fractional_linear sl2_s z))) (:int)) /\
        (!A z. A IN congruence_subgroup_0 l /\ z IN upper_halfplane
         ==> FF(fractional_linear A z) = FF z)
        ==> ?e. !n.
          e n IN ring_carrier
            (subring_generated (laurent_field rational_field)
               (modular_jq rational_field INSERT
                IMAGE (laurent_const rational_field)
                      (ring_carrier rational_field))) /\
                 coeff n (ring_sum (poly_ring (laurent_field k) (:1)) (0..l)
                 (\i. ring_mul (poly_ring (laurent_field k) (:1))
                        (poly_const (laurent_field k)
                           (if i = 0
                            then laurent_qexpand k l
                                   (laurent_coeffmap (rational_field,k) h f)
                            else laurent_qtwist k (ring_pow k c (i - 1))
                                   (laurent_coeffmap (rational_field,k) h g)))
                        (ring_product (poly_ring (laurent_field k) (:1))
                           ((0..l) DELETE i)
                           (\m. poly_sub (laurent_field k)
                                  (poly_var (laurent_field k) one)
                                  (poly_const (laurent_field k)
                                     (modular_phiconj k l c m)))))) =
          laurent_coeffmap (rational_field,k) h
            (laurent_qexpand rational_field l (e n)) /\
          (!z. z IN upper_halfplane
               ==> ((\m:int. Cx(laurent_coeff rational_field m (e n)) *
                             nome (&1) (Cx(real_of_int m) * z))
                    family_sums
                        (coeff n (ring_sum (poly_ring complex_ring (:1)) (0..l)
               (\i. ring_mul (poly_ring complex_ring (:1))
                      (poly_const complex_ring
                        (FF(fractional_linear
                            (if i = 0 then ring_matrix_1 integer_ring
                                    else ring_matrix_mul integer_ring sl2_s
                                        (ring_mat2 (&1) (&(i - 1)) (&0) (&1)))
                                   z)))
                      (ring_product (poly_ring complex_ring (:1))
                         ((0..l) DELETE i)
                         (\j. poly_sub complex_ring (poly_var complex_ring one)
                                (poly_const complex_ring
                                  (eisenstein_e 4
                                   (fractional_linear
                                    (ring_mat2 (&l) (&0) (&0) (&1))
                                    (fractional_linear
                                     (if j = 0 then ring_matrix_1 integer_ring
                                              else ring_matrix_mul integer_ring
                                                  sl2_s
                                                     (ring_mat2 (&1) (&(j - 1))
                                                         (&0) (&1)))
                                             z)) pow 3 /
                                   modular_discriminant
                                       (fractional_linear
                                        (ring_mat2 (&l) (&0) (&0) (&1))
                                    (fractional_linear
                                     (if j = 0 then ring_matrix_1 integer_ring
                                              else ring_matrix_mul integer_ring
                                                  sl2_s
                                                     (ring_mat2 (&1) (&(j - 1))
                                                         (&0) (&1)))
                                             z)))))))))) (:int))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `~(c:A = ring_0 k)` ASSUME_TAC THENL
  [DISCH_TAC THEN UNDISCH_TAC `ring_order k (c:A) = l` THEN
   ASM_SIMP_TAC[RING_ORDER_0; FIELD_IMP_NONTRIVIAL_RING]; ALL_TAC] THEN
  MP_TAC FIELD_RATIONAL_FIELD THEN DISCH_TAC THEN
  MP_TAC FIELD_COMPLEX_RING THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(rational_field,complex_ring) ((sg:A->complex) o h)`
  ASSUME_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!B w. B IN congruence_subgroup_0 l /\ w IN upper_halfplane
          ==> eisenstein_e 4
              (fractional_linear (ring_mat2 (&l) (&0) (&0) (&1):mat2)
               (fractional_linear B w)) pow 3 /
              modular_discriminant
                  (fractional_linear (ring_mat2 (&l) (&0) (&0) (&1):mat2)
                   (fractional_linear B w)) =
              eisenstein_e 4
                  (fractional_linear (ring_mat2 (&l) (&0) (&0) (&1):mat2) w)
                  pow 3 /
              modular_discriminant
                  (fractional_linear (ring_mat2 (&l) (&0) (&0) (&1):mat2) w)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`l:num`; `B:mat2`] EXISTS_SL2_HECKE_DIAG_MATRIX_SMUL_EQ) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `B':mat2` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC E4_CUBE_DIV_DISCRIMINANT_SMUL THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[MOEBIUS_HECKE_DIAG_MATRIX] THEN
    MATCH_MP_TAC UHP_CMUL_NUM THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `n:num` THEN
  MP_TAC(ISPECL
   [`k:A ring`; `h:real->A`; `l:num`; `c:A`;
    `f:((1->num)->real)#((1->num)->real)->bool`;
    `g:((1->num)->real)#((1->num)->real)->bool`; `n:num`]
   LAURENT_QSLOTS_INTERP_COEFF_DESCENDS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:((1->num)->real)#((1->num)->real)->bool`
    STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `e:((1->num)->real)#((1->num)->real)->bool` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> q /\ p`) THEN CONJ_TAC THENL
   [X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC MODULAR_QSLOTS_HASSUM_COSETINTERP_COEFF THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `h:real->A`; `sg:A->complex`; `c:A`;
      `f:((1->num)->real)#((1->num)->real)->bool`;
      `g:((1->num)->real)#((1->num)->real)->bool`] THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC THEN MATCH_MP_TAC MEM_ADJOIN_JQ_OF_HASSUM_OF_SLASH_INVARIANT THEN
    EXISTS_TAC
`\w. coeff n (ring_sum (poly_ring complex_ring (:1)) (0..l)
            (\i. ring_mul (poly_ring complex_ring (:1))
                   (poly_const complex_ring
                     (FF(fractional_linear
                         (if i = 0 then ring_matrix_1 integer_ring
                                 else ring_matrix_mul integer_ring sl2_s
                                     (ring_mat2 (&1) (&(i - 1)) (&0)
                                      (&1):mat2))
                                w)))
                   (ring_product (poly_ring complex_ring (:1))
                      ((0..l) DELETE i)
                      (\j. poly_sub complex_ring (poly_var complex_ring one)
                             (poly_const complex_ring
                               (eisenstein_e 4
                                (fractional_linear
                                 (ring_mat2 (&l) (&0) (&0) (&1):mat2)
                                 (fractional_linear
                                  (if j = 0 then ring_matrix_1 integer_ring
                                           else ring_matrix_mul integer_ring
                                               sl2_s
                                                  (ring_mat2 (&1) (&(j - 1))
                                                      (&0) (&1):mat2))
                                          w)) pow 3 /
                                modular_discriminant
                                    (fractional_linear
                                     (ring_mat2 (&l) (&0) (&0) (&1):mat2)
                                 (fractional_linear
                                  (if j = 0 then ring_matrix_1 integer_ring
                                           else ring_matrix_mul integer_ring
                                               sl2_s
                                                  (ring_mat2 (&1) (&(j - 1))
                                                      (&0) (&1):mat2))
                                          w))))))))` THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`l:num`; `FF:complex->complex`;
      `\w. eisenstein_e 4
          (fractional_linear (ring_mat2 (&l) (&0) (&0) (&1):mat2) w)
          pow
          3 /
           modular_discriminant
               (fractional_linear (ring_mat2 (&l) (&0) (&0) (&1):mat2) w)`;
      `A:mat2`; `z:complex`; `n:num`]
     MODULAR_COSETINTERP_COEFF_SL2Z_INVARIANT) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* -------------------------------------------------------------------------- *)
(* Helper: the sum of e n times (jq(q^l))^n for n <= l maps under the         *)
(* coefficient map and the q-expansion to the image of f times the product of *)
(* the differences of the conjugates of jq.                                   *)
(* -------------------------------------------------------------------------- *)
let X0_FULL_INTERP_SUM_MUL_DHAT = prove
 (`!(k:A ring) (h:real->A) l c f g
    (e:num->((1->num)->real)#((1->num)->real)->bool).
        field k /\ ring_homomorphism(rational_field,k) h /\ prime l /\
        c IN ring_carrier k /\ ring_order k c = l /\
        f IN ring_carrier(laurent_field rational_field) /\
        g IN ring_carrier(laurent_field rational_field) /\
        (!n. e n IN ring_carrier
                       (subring_generated (laurent_field rational_field)
                          (modular_jq rational_field INSERT
                           IMAGE (laurent_const rational_field)
                                 (ring_carrier rational_field))) /\
                 coeff n (ring_sum (poly_ring (laurent_field k) (:1)) (0..l)
                 (\i. ring_mul (poly_ring (laurent_field k) (:1))
                        (poly_const (laurent_field k)
                           (if i = 0
                            then laurent_qexpand k l
                                   (laurent_coeffmap (rational_field,k) h f)
                            else laurent_qtwist k (ring_pow k c (i - 1))
                                   (laurent_coeffmap (rational_field,k) h g)))
                        (ring_product (poly_ring (laurent_field k) (:1))
                           ((0..l) DELETE i)
                           (\m. poly_sub (laurent_field k)
                                  (poly_var (laurent_field k) one)
                                  (poly_const (laurent_field k)
                                     (modular_phiconj k l c m)))))) =
                 laurent_coeffmap (rational_field,k) h
                   (laurent_qexpand rational_field l (e n)))
        ==> laurent_coeffmap (rational_field,k) h
              (laurent_qexpand rational_field l
                (ring_sum (laurent_field rational_field) (0..l)
                  (\n. ring_mul (laurent_field rational_field) (e n)
                         (ring_pow (laurent_field rational_field)
                            (laurent_qexpand rational_field l
                               (modular_jq rational_field)) n)))) =
                ring_mul (laurent_field k)
                  (laurent_coeffmap (rational_field,k) h
                     (laurent_qexpand rational_field l f))
                  (ring_product (laurent_field k) ((0..l) DELETE 0)
                     (\m. ring_sub (laurent_field k) (modular_phiconj k l c 0)
                                     (modular_phiconj k l c m)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "e") THEN
  SUBGOAL_THEN `~((l:num) = 0)` ASSUME_TAC THENL
  [ASM_SMT_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `~(c:A = ring_0 k)` ASSUME_TAC THENL
  [DISCH_TAC THEN UNDISCH_TAC `ring_order k (c:A) = l` THEN
   ASM_SIMP_TAC[RING_ORDER_0; FIELD_IMP_NONTRIVIAL_RING]; ALL_TAC] THEN
  MP_TAC FIELD_RATIONAL_FIELD THEN DISCH_TAC THEN
  ABBREV_TAC
   `io = laurent_coeffmap (rational_field,k) (h:real->A) o
         laurent_qexpand rational_field l` THEN
  SUBGOAL_THEN
   `ring_homomorphism(laurent_field rational_field,laurent_field k)
      (io:(((1->num)->real)#((1->num)->real)->bool)->
            (((1->num)->A)#((1->num)->A)->bool))`
  ASSUME_TAC THENL
  [EXPAND_TAC "io" THEN MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
   EXISTS_TAC `laurent_field rational_field` THEN
   ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND;
                RING_HOMOMORPHISM_LAURENT_COEFFMAP];
   ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. laurent_coeffmap (rational_field,k) (h:real->A)
          (laurent_qexpand rational_field l x) =
        (io:(((1->num)->real)#((1->num)->real)->bool)->
            (((1->num)->A)#((1->num)->A)->bool)) x`
  (fun th -> REWRITE_TAC[th] THEN RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
  [EXPAND_TAC "io" THEN REWRITE_TAC[o_THM]; ALL_TAC] THEN
  ABBREV_TAC
   `P = (ring_sum (poly_ring (laurent_field (k:A ring)) (:1)) (0..l)
        (\i. ring_mul (poly_ring (laurent_field k) (:1))
               (poly_const (laurent_field k)
                  (if i = 0
                   then laurent_qexpand k l
                          (laurent_coeffmap (rational_field,k) h f)
                   else laurent_qtwist k (ring_pow k c (i - 1))
                          (laurent_coeffmap (rational_field,k) h g)))
               (ring_product (poly_ring (laurent_field k) (:1))
                  ((0..l) DELETE i)
                  (\m. poly_sub (laurent_field k)
                         (poly_var (laurent_field k) one)
                         (poly_const (laurent_field k)
                            (modular_phiconj k l c m))))))` THEN
  SUBGOAL_THEN `P IN ring_carrier(poly_ring (laurent_field (k:A ring)) (:1))`
  ASSUME_TAC THENL [EXPAND_TAC "P" THEN REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
  ABBREV_TAC `X = ring_carrier(x0_function_field rational_field l)` THEN
  SUBGOAL_THEN `X subfield_of laurent_field rational_field` ASSUME_TAC THENL
  [EXPAND_TAC "X" THEN REWRITE_TAC[x0_function_field] THEN
   MATCH_MP_TAC SUBFIELD_SUBFIELD_GENERATED THEN ASM_SIMP_TAC[LAURENT_FIELD];
   ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(subring_generated (laurent_field rational_field)
       (modular_jq rational_field INSERT
        IMAGE (laurent_const rational_field) (ring_carrier rational_field)))
    SUBSET X`
  ASSUME_TAC THENL
  [MATCH_MP_TAC SUBRING_GENERATED_MINIMAL THEN
   ASM_SIMP_TAC[SUBFIELD_IMP_SUBRING_OF] THEN
   EXPAND_TAC "X" THEN
   REWRITE_TAC[x0_function_field; INSERT_SUBSET; SUBSET; FORALL_IN_IMAGE] THEN
   CONJ_TAC THEN REPEAT STRIP_TAC THEN
   MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
   ASM_SIMP_TAC[MODULAR_JQ; LAURENT_CONST; IN_UNION; IN_INSERT;
                FUN_IN_IMAGE];
   ALL_TAC] THEN
  SUBGOAL_THEN `X SUBSET ring_carrier(laurent_field rational_field)`
  ASSUME_TAC THENL [ASM_SMT_TAC[subfield_of; subring_of]; ALL_TAC] THEN
  SUBGOAL_THEN `!n. (e:num->((1->num)->real)#((1->num)->real)->bool) n IN X`
  ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_qexpand rational_field l (modular_jq rational_field) IN X`
  ASSUME_TAC THENL
  [EXPAND_TAC "X" THEN MATCH_MP_TAC X0_FUNCTION_FIELD_GENERATION_PRIME THEN
   ASM_REWRITE_TAC[DIVIDES_REFL];
   ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand)
    (MATCH_MP RING_HOMOMORPHISM_SUM (ASSUME
     `ring_homomorphism(laurent_field rational_field,laurent_field k)
        (io:(((1->num)->real)#((1->num)->real)->bool)->
            (((1->num)->A)#((1->num)->A)->bool))`)) o
    lhand o snd) THEN
  ANTS_TAC THENL
  [REWRITE_TAC[FINITE_NUMSEG] THEN REPEAT STRIP_TAC THEN
   MATCH_MP_TAC RING_MUL THEN CONJ_TAC THENL
   [ASM_SMT_TAC[SUBSET]; MATCH_MP_TAC RING_POW THEN ASM_SMT_TAC[SUBSET]];
   DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `!n. (e:num->((1->num)->real)#((1->num)->real)->bool) n IN
        ring_carrier(laurent_field rational_field) /\
        (io:(((1->num)->real)#((1->num)->real)->bool)->
            (((1->num)->A)#((1->num)->A)->bool)) (e n) =
        coeff n (P:(1->num)->((1->num)->A)#((1->num)->A)->bool)`
  ASSUME_TAC THENL
  [GEN_TAC THEN CONJ_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
   REMOVE_THEN "e" (MP_TAC o SPEC `n:num`) THEN MESON_TAC[];
   ALL_TAC] THEN
  REMOVE_THEN "e" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `laurent_qexpand rational_field l (modular_jq rational_field) IN
    ring_carrier(laurent_field rational_field) /\
    (io:(((1->num)->real)#((1->num)->real)->bool)->
            (((1->num)->A)#((1->num)->A)->bool))
      (laurent_qexpand rational_field l (modular_jq rational_field)) =
    modular_phiconj k l (c:A) 0`
  STRIP_ASSUME_TAC THENL
  [CONJ_TAC THENL [ASM_SIMP_TAC[LAURENT_QEXPAND; MODULAR_JQ]; ALL_TAC] THEN
   EXPAND_TAC "io" THEN REWRITE_TAC[o_THM] THEN
   ASM_SIMP_TAC[MODULAR_PHICONJ_0; LAURENT_QEXPAND_QEXPAND; LAURENT_QEXPAND;
                MODULAR_JQ; LAURENT_COEFFMAP_QEXPAND; MODULAR_JQ_COEFFMAP];
   ALL_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `poly_eval (laurent_field k)
                (P:(1->num)->((1->num)->A)#((1->num)->A)->bool)
                (modular_phiconj k l (c:A) 0)` THEN
  CONJ_TAC THENL
  [MP_TAC(ISPECL [`laurent_field(k:A ring)`;
                  `P:(1->num)->((1->num)->A)#((1->num)->A)->bool`;
                  `modular_phiconj k l (c:A) 0`; `l:num`]
     POLY_EVAL_COEFF) THEN
   ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [UNDISCH_TAC
       `P IN ring_carrier(poly_ring (laurent_field (k:A ring)) (:1))` THEN
      SIMP_TAC[POLY_RING_CLAUSES; IN_ELIM_THM];
      MATCH_MP_TAC MODULAR_PHICONJ_IN_CARRIER THEN ASM_REWRITE_TAC[];
      EXPAND_TAC "P" THEN MATCH_MP_TAC POLY_INTERP_DEG_LE THEN
      REWRITE_TAC[FINITE_NUMSEG; CARD_NUMSEG; IN_NUMSEG; LE_0; SUB_0;
                  LE_REFL] THEN
      ASM_SIMP_TAC[MODULAR_PHICONJ_IN_CARRIER] THEN GEN_TAC THEN
      COND_CASES_TAC THEN
      ASM_SIMP_TAC[LAURENT_QEXPAND; LAURENT_COEFF_QTWIST; RING_POW;
                   INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                   LAURENT_COEFFMAP]];
    DISCH_THEN SUBST1_TAC] THEN
   MATCH_MP_TAC RING_SUM_EQ THEN
   X_GEN_TAC `n:num` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
   MP_TAC(ISPECL
    [`(e:num->((1->num)->real)#((1->num)->real)->bool) n`;
     `ring_pow (laurent_field rational_field)
        (laurent_qexpand rational_field l (modular_jq rational_field)) n`]
    (MATCH_MP RING_HOMOMORPHISM_MUL (ASSUME
     `ring_homomorphism(laurent_field rational_field,laurent_field k)
        (io:(((1->num)->real)#((1->num)->real)->bool)->
            (((1->num)->A)#((1->num)->A)->bool))`))) THEN
   ANTS_TAC THENL [ASM_SMT_TAC[RING_POW]; DISCH_THEN SUBST1_TAC] THEN
   MP_TAC(ISPECL
    [`laurent_qexpand rational_field l (modular_jq rational_field)`; `n:num`]
    (MATCH_MP RING_HOMOMORPHISM_POW (ASSUME
     `ring_homomorphism(laurent_field rational_field,laurent_field k)
        (io:(((1->num)->real)#((1->num)->real)->bool)->
            (((1->num)->A)#((1->num)->A)->bool))`))) THEN
   ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
   ASM_REWRITE_TAC[];
   ALL_TAC] THEN
  EXPAND_TAC "P" THEN
  MP_TAC(ISPECL
   [`laurent_field(k:A ring)`; `0..l`;
    `\i. if i = 0
         then laurent_qexpand k l (laurent_coeffmap (rational_field,k) h f)
         else laurent_qtwist k (ring_pow k c (i - 1))
                (laurent_coeffmap (rational_field,k) (h:real->A) g)`;
    `modular_phiconj k l (c:A)`; `0`] POLY_INTERP_EVAL_NODE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
  [REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG; LE_0] THEN
   ASM_SIMP_TAC[MODULAR_PHICONJ_IN_CARRIER] THEN GEN_TAC THEN
   COND_CASES_TAC THEN
   ASM_SIMP_TAC[LAURENT_QEXPAND; LAURENT_COEFF_QTWIST; RING_POW;
                INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                LAURENT_COEFFMAP];
   DISCH_THEN SUBST1_TAC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  EXPAND_TAC "io" THEN REWRITE_TAC[o_THM] THEN
  ASM_SIMP_TAC[LAURENT_COEFFMAP_QEXPAND]);;

(* -------------------------------------------------------------------------- *)
(* Helper: level-l q-expansion sums of the sum of laurent_qexpand l (e n)     *)
(* times jq^n for n <= l, with the value at S z.                              *)
(* -------------------------------------------------------------------------- *)
let HASSUM_QPARAM_S_QEXPAND_JQ_SUM = prove
 (`!l (e:num->((1->num)->real)#((1->num)->real)->bool)
     (XI:num->complex->complex) z.
        ~(l = 0) /\
        (!n. e n IN ring_carrier(laurent_field rational_field)) /\
        (!n w. w IN upper_halfplane
               ==> ((\m:int. Cx(laurent_coeff rational_field m (e n)) *
                             nome (&1) (Cx(real_of_int m) * w))
                    family_sums (XI n w)) (:int)) /\
        (!n A w. A IN group_carrier modular_group /\ w IN upper_halfplane
         ==> XI n (fractional_linear A w) = XI n w) /\
        z IN upper_halfplane
        ==> ((\m:int. Cx(laurent_coeff rational_field m
                       (ring_sum (laurent_field rational_field) (0..l)
                         (\n. ring_mul (laurent_field rational_field)
                                (laurent_qexpand rational_field l (e n))
                                (ring_pow (laurent_field rational_field)
                                   (modular_jq rational_field) n)))) *
                      nome (&l) (Cx(real_of_int m) * z))
             family_sums (vsum (0..l)
                           (\n. XI n (fractional_linear sl2_s z) *
                                (eisenstein_e 4
                                 (fractional_linear
                                  (ring_mat2 (&l) (&0) (&0) (&1))
                                              (fractional_linear sl2_s z)) pow
                                                  3 /
                                 modular_discriminant
                                     (fractional_linear
                                      (ring_mat2 (&l) (&0) (&0) (&1))
                                             (fractional_linear sl2_s z))) pow
                                                 n)))
             (:int)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC FIELD_RATIONAL_FIELD THEN DISCH_TAC THEN
  MP_TAC FIELD_COMPLEX_RING THEN DISCH_TAC THEN
  MP_TAC RING_HOMOMORPHISM_RATIONAL_COMPLEX_CX THEN DISCH_TAC THEN
  ABBREV_TAC `C = laurent_coeffmap (rational_field,complex_ring) Cx` THEN
  SUBGOAL_THEN
   `ring_homomorphism(laurent_field rational_field,laurent_field complex_ring)
      (C:(((1->num)->real)#((1->num)->real)->bool)->
         (((1->num)->complex)#((1->num)->complex)->bool))`
  ASSUME_TAC THENL
   [EXPAND_TAC "C" THEN MATCH_MP_TAC RING_HOMOMORPHISM_LAURENT_COEFFMAP THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x m. x IN ring_carrier(laurent_field rational_field)
          ==> (C:(((1->num)->real)#((1->num)->real)->bool)->
                 (((1->num)->complex)#((1->num)->complex)->bool)) x IN
              ring_carrier(laurent_field complex_ring) /\
              laurent_coeff complex_ring m (C x) =
              Cx(laurent_coeff rational_field m x)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN EXPAND_TAC "C" THEN
    ASM_SIMP_TAC[LAURENT_COEFFMAP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_jq rational_field IN ring_carrier(laurent_field rational_field)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[MODULAR_JQ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. laurent_qexpand rational_field l
          ((e:num->((1->num)->real)#((1->num)->real)->bool) n) IN
        ring_carrier(laurent_field rational_field) /\
        laurent_qexpand complex_ring l
          ((C:(((1->num)->real)#((1->num)->real)->bool)->
              (((1->num)->complex)#((1->num)->complex)->bool)) (e n)) IN
        ring_carrier(laurent_field complex_ring) /\
        C(modular_jq rational_field) IN
        ring_carrier(laurent_field complex_ring)`
  ASSUME_TAC THENL [GEN_TAC THEN ASM_SIMP_TAC[LAURENT_QEXPAND]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(C:(((1->num)->real)#((1->num)->real)->bool)->
       (((1->num)->complex)#((1->num)->complex)->bool))
    (ring_sum (laurent_field rational_field) (0..l)
       (\n. ring_mul (laurent_field rational_field)
              (laurent_qexpand rational_field l (e n))
              (ring_pow (laurent_field rational_field)
                 (modular_jq rational_field) n))) =
    ring_sum (laurent_field complex_ring) (0..l)
       (\n. ring_mul (laurent_field complex_ring)
              (laurent_qexpand complex_ring l (C(e n)))
              (ring_pow (laurent_field complex_ring)
                 (C(modular_jq rational_field)) n))`
  (LABEL_TAC "sum") THENL
   [FIRST_ASSUM(MP_TAC o ISPECL
     [`\n. ring_mul (laurent_field rational_field)
            (laurent_qexpand rational_field l
              ((e:num->((1->num)->real)#((1->num)->real)->bool) n))
            (ring_pow (laurent_field rational_field)
               (modular_jq rational_field) n)`; `0..l`] o
                MATCH_MP RING_HOMOMORPHISM_SUM) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC RING_MUL THEN
      ASM_SIMP_TAC[LAURENT_QEXPAND; RING_POW; MODULAR_JQ];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    REWRITE_TAC[o_THM] THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
      MATCH_MP RING_HOMOMORPHISM_POW th;
      LAURENT_QEXPAND; RING_POW; MODULAR_JQ]) THEN
    EXPAND_TAC "C" THEN ASM_SIMP_TAC[LAURENT_COEFFMAP_QEXPAND];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN upper_halfplane
        ==> ((\m:int. Cx(laurent_coeff rational_field m
                           (modular_jq rational_field)) *
                      nome (&l) (Cx(real_of_int m) * w))
             family_sums
                 (eisenstein_e 4
                  (fractional_linear (ring_mat2 (&l) (&0) (&0) (&1):mat2)
                                (fractional_linear sl2_s w)) pow 3 /
                   modular_discriminant
                       (fractional_linear (ring_mat2 (&l) (&0) (&0) (&1):mat2)
                        (fractional_linear sl2_s w))))
             (:int)`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `fractional_linear (ring_mat2 (&l) (&0) (&0) (&1):mat2)
         (fractional_linear sl2_s w) =
      fractional_linear sl2_s (fractional_linear (hecke_matrix l 0) w)`
    SUBST1_TAC THENL
     [REWRITE_TAC[MOEBIUS_HECKE_DIAG_MATRIX; MOEBIUS_HECKE_MATRIX;
                  FRACTIONAL_LINEAR_S;
                  complex_div; COMPLEX_INV_MUL; COMPLEX_INV_INV;
                  COMPLEX_ADD_RID] THEN
      CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    ASM_SIMP_TAC[E4_CUBE_DIV_DISCRIMINANT_SMUL; MAT2_S_IN_SL2Z;
                 UHP_MOEBIUS_HECKE_MATRIX] THEN
    MP_TAC(ISPECL
     [`l:num`; `0`;
      `(C:(((1->num)->real)#((1->num)->real)->bool)->
          (((1->num)->complex)#((1->num)->complex)->bool))
       (modular_jq rational_field)`;
      `\y:complex. eisenstein_e 4 y pow 3 / modular_discriminant y`]
     HASSUM_QPARAM_HECKE_MATRIX_SMUL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:complex` THEN DISCH_TAC THEN
      MP_TAC(SPEC `y:complex` HASSUM_JQ_QPARAM) THEN ASM_SIMP_TAC[];
      DISCH_THEN(MP_TAC o SPEC `w:complex`) THEN
      ASM_SIMP_TAC[COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO; CEXP_0;
                   COMPLEX_MUL_LID]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n w. w IN upper_halfplane
          ==> ((\m:int. laurent_coeff complex_ring m
                  (ring_mul (laurent_field complex_ring)
                    (laurent_qexpand complex_ring l
                      ((C:(((1->num)->real)#((1->num)->real)->bool)->
                          (((1->num)->complex)#((1->num)->complex)->bool))
                       (e n)))
                    (ring_pow (laurent_field complex_ring)
                      (C(modular_jq rational_field)) n)) *
                  nome (&l) (Cx(real_of_int m) * w))
               family_sums (XI n (fractional_linear sl2_s w) *
                            (eisenstein_e 4
                             (fractional_linear
                              (ring_mat2 (&l) (&0) (&0) (&1):mat2)
                                          (fractional_linear sl2_s w)) pow 3 /
                             modular_discriminant
                                 (fractional_linear
                                  (ring_mat2 (&l) (&0) (&0) (&1):mat2)
                                         (fractional_linear sl2_s w))) pow n))
                                             (:int)`
  ASSUME_TAC THENL
   [X_GEN_TAC `n:num` THEN MATCH_MP_TAC HASSUM_QPARAM_MUL_LAURENT THEN
    ASM_SIMP_TAC[REAL_OF_NUM_LT; LT_NZ; RING_POW] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `y:complex` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[MAT2_S_IN_SL2Z] THEN
      MP_TAC(ISPECL
       [`l:num`;
        `(C:(((1->num)->real)#((1->num)->real)->bool)->
            (((1->num)->complex)#((1->num)->complex)->bool)) (e(n:num))`;
        `(XI:num->complex->complex) n`]
       HASSUM_QPARAM_QEXPAND_CONVERSE) THEN
      ASM_SIMP_TAC[];
      MP_TAC(ISPECL
       [`&l:real`;
        `(C:(((1->num)->real)#((1->num)->real)->bool)->
            (((1->num)->complex)#((1->num)->complex)->bool))
         (modular_jq rational_field)`;
        `\w. eisenstein_e 4
            (fractional_linear (ring_mat2 (&l) (&0) (&0) (&1):mat2)
                          (fractional_linear sl2_s w)) pow 3 /
             modular_discriminant
                 (fractional_linear (ring_mat2 (&l) (&0) (&0) (&1):mat2)
                  (fractional_linear sl2_s w))`]
       HASSUM_QPARAM_POW_LAURENT_ALL_N) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[REAL_OF_NUM_LT; LT_NZ];
        DISCH_THEN(MP_TAC o SPEC `n:num`) THEN REWRITE_TAC[]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`&l:real`; `0..l`;
    `\n. ring_mul (laurent_field complex_ring)
           (laurent_qexpand complex_ring l
             ((C:(((1->num)->real)#((1->num)->real)->bool)->
                 (((1->num)->complex)#((1->num)->complex)->bool)) (e n)))
           (ring_pow (laurent_field complex_ring)
             (C(modular_jq rational_field)) n)`;
    `\n w. (XI:num->complex->complex) n (fractional_linear sl2_s w) *
           (eisenstein_e 4
            (fractional_linear (ring_mat2 (&l) (&0) (&0) (&1):mat2)
             (fractional_linear sl2_s w)) pow 3 /
            modular_discriminant
                (fractional_linear (ring_mat2 (&l) (&0) (&0) (&1):mat2)
                 (fractional_linear sl2_s w))) pow n`]
   HASSUM_QPARAM_RING_SUM_LAURENT) THEN
  REWRITE_TAC[FINITE_NUMSEG] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MUL THEN
      ASM_SIMP_TAC[LAURENT_QEXPAND; RING_POW; MODULAR_JQ];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]];
    DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN
    REMOVE_THEN "sum" (fun th -> REWRITE_TAC[GSYM th]) THEN
    ASM_SIMP_TAC[RING_SUM]]);;

(* -------------------------------------------------------------------------- *)
(* Helper: from the two interpolation identities at the cusp infinity, the    *)
(* transported sum for f equals g times the transported sum for 1.            *)
(* -------------------------------------------------------------------------- *)
let MODULAR_QSLOTS_S_SUM_EQ_MUL = prove
 (`!l (e:num->((1->num)->real)#((1->num)->real)->bool) e1
     (XI:num->complex->complex) XI1 (FF:complex->complex) g
     (PR:complex->complex).
        ~(l = 0) /\
        (!n. e n IN ring_carrier(laurent_field rational_field)) /\
        (!n. e1 n IN ring_carrier(laurent_field rational_field)) /\
        g IN ring_carrier(laurent_field rational_field) /\
        (!n w. w IN upper_halfplane
               ==> ((\m:int. Cx(laurent_coeff rational_field m (e n)) *
                             nome (&1) (Cx(real_of_int m) * w))
                    family_sums (XI n w)) (:int)) /\
        (!n w. w IN upper_halfplane
               ==> ((\m:int. Cx(laurent_coeff rational_field m (e1 n)) *
                             nome (&1) (Cx(real_of_int m) * w))
                    family_sums (XI1 n w)) (:int)) /\
        (!n A w. A IN group_carrier modular_group /\ w IN upper_halfplane
         ==> XI n (fractional_linear A w) = XI n w) /\
        (!n A w. A IN group_carrier modular_group /\ w IN upper_halfplane
         ==> XI1 n (fractional_linear A w) = XI1 n w) /\
        (!w. w IN upper_halfplane
             ==> ((\m:int. Cx(laurent_coeff rational_field m g) *
                           nome (&l) (Cx(real_of_int m) * w))
                  family_sums (FF(fractional_linear sl2_s w))) (:int)) /\
        (!w. w IN upper_halfplane
             ==> vsum (0..l)
                   (\n. XI n w *
                        (eisenstein_e 4
                         (fractional_linear (ring_mat2 (&l) (&0) (&0) (&1)) w)
                             pow 3 /
                         modular_discriminant
                             (fractional_linear (ring_mat2 (&l) (&0) (&0) (&1))
                              w)) pow n) =
                 FF w * PR w) /\
        (!w. w IN upper_halfplane
             ==> vsum (0..l)
                   (\n. XI1 n w *
                        (eisenstein_e 4
                         (fractional_linear (ring_mat2 (&l) (&0) (&0) (&1)) w)
                             pow 3 /
                         modular_discriminant
                             (fractional_linear (ring_mat2 (&l) (&0) (&0) (&1))
                              w)) pow n) =
                 PR w)
        ==> ring_sum (laurent_field rational_field) (0..l)
              (\n. ring_mul (laurent_field rational_field)
                     (laurent_qexpand rational_field l (e n))
                     (ring_pow (laurent_field rational_field)
                        (modular_jq rational_field) n)) =
            ring_mul (laurent_field rational_field) g
              (ring_sum (laurent_field rational_field) (0..l)
                (\n. ring_mul (laurent_field rational_field)
                       (laurent_qexpand rational_field l (e1 n))
                       (ring_pow (laurent_field rational_field)
                          (modular_jq rational_field) n)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC FIELD_RATIONAL_FIELD THEN DISCH_TAC THEN
  MP_TAC FIELD_COMPLEX_RING THEN DISCH_TAC THEN
  MP_TAC RING_HOMOMORPHISM_RATIONAL_COMPLEX_CX THEN DISCH_TAC THEN
  SUBGOAL_THEN `!w. w IN upper_halfplane
      ==> fractional_linear sl2_s w IN upper_halfplane` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[sl2_s; INTEGER_MATRIX_DET_MAT2] THEN
    (INT_ARITH_TAC ORELSE REAL_ARITH_TAC);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:num`; `e:num->((1->num)->real)#((1->num)->real)->bool`;
                 `XI:num->complex->complex`]
    HASSUM_QPARAM_S_QEXPAND_JQ_SUM) THEN
  MP_TAC(ISPECL [`l:num`; `e1:num->((1->num)->real)#((1->num)->real)->bool`;
                 `XI1:num->complex->complex`]
    HASSUM_QPARAM_S_QEXPAND_JQ_SUM) THEN
  ASM_SIMP_TAC[] THEN
  ABBREV_TAC
   `X = ring_sum (laurent_field rational_field) (0..l)
          (\n. ring_mul (laurent_field rational_field)
                 (laurent_qexpand rational_field l
                    ((e:num->((1->num)->real)#((1->num)->real)->bool) n))
                 (ring_pow (laurent_field rational_field)
                    (modular_jq rational_field) n))` THEN
  ABBREV_TAC
   `Y = ring_sum (laurent_field rational_field) (0..l)
          (\n. ring_mul (laurent_field rational_field)
                 (laurent_qexpand rational_field l
                    ((e1:num->((1->num)->real)#((1->num)->real)->bool) n))
                 (ring_pow (laurent_field rational_field)
                    (modular_jq rational_field) n))` THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `X IN ring_carrier(laurent_field rational_field) /\
    Y IN ring_carrier(laurent_field rational_field)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["X"; "Y"] THEN REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
  ABBREV_TAC `C = laurent_coeffmap (rational_field,complex_ring) Cx` THEN
  SUBGOAL_THEN
   `ring_monomorphism(laurent_field rational_field,laurent_field complex_ring)
      (C:(((1->num)->real)#((1->num)->real)->bool)->
         (((1->num)->complex)#((1->num)->complex)->bool))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[LAURENT_FIELD; FIELD_IMP_NONTRIVIAL_RING] THEN
    EXPAND_TAC "C" THEN MATCH_MP_TAC RING_HOMOMORPHISM_LAURENT_COEFFMAP THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x m. x IN ring_carrier(laurent_field rational_field)
          ==> (C:(((1->num)->real)#((1->num)->real)->bool)->
                 (((1->num)->complex)#((1->num)->complex)->bool)) x IN
              ring_carrier(laurent_field complex_ring) /\
              laurent_coeff complex_ring m (C x) =
              Cx(laurent_coeff rational_field m x)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN EXPAND_TAC "C" THEN
    ASM_SIMP_TAC[LAURENT_COEFFMAP];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT2 o REWRITE_RULE[ring_monomorphism]) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_MUL] THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
      (CONJUNCT1(REWRITE_RULE[ring_monomorphism] th))]) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC LAURENT_QPARAM_COEFF_UNIQUE THEN
  EXISTS_TAC `&l:real` THEN
  EXISTS_TAC `\w. (FF:complex->complex)(fractional_linear sl2_s w) *
                  (PR:complex->complex)(fractional_linear sl2_s w)` THEN
  ASM_SIMP_TAC[REAL_OF_NUM_LT; LT_NZ; RING_MUL] THEN
  X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_mul (laurent_field complex_ring)
      ((C:(((1->num)->real)#((1->num)->real)->bool)->
        (((1->num)->complex)#((1->num)->complex)->bool)) g) (C Y) =
    C(ring_mul (laurent_field rational_field) g Y)`
  ASSUME_TAC THENL
   [CONV_TAC SYM_CONV THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL o CONJUNCT1 o
                REWRITE_RULE[ring_monomorphism]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`&l:real`; `(C:(((1->num)->real)#((1->num)->real)->bool)->
        (((1->num)->complex)#((1->num)->complex)->bool)) g`;
    `(C:(((1->num)->real)#((1->num)->real)->bool)->
        (((1->num)->complex)#((1->num)->complex)->bool)) Y`;
    `\z. (FF:complex->complex)(fractional_linear sl2_s z)`;
    `\z. (PR:complex->complex)(fractional_linear sl2_s z)`]
   HASSUM_QPARAM_MUL_LAURENT) THEN
  ASM_SIMP_TAC[REAL_OF_NUM_LT; LT_NZ; RING_MUL]);;

(* -------------------------------------------------------------------------- *)
(* Helper: a Fricke automorphism maps the sum of e n times (jq(q^l))^n to the *)
(* sum of laurent_qexpand l (e n) times jq^n.                                 *)
(* -------------------------------------------------------------------------- *)
let FRICKE_AUT_FULL_INTERP_SUM = prove
 (`!l s (e:num->((1->num)->real)#((1->num)->real)->bool) N.
        ~(l = 0) /\
        s IN group_carrier
              (galois_group
                (rational_field,x0_function_field_full rational_field l)
                (laurent_const rational_field)) /\
        is_fricke_aut_full l s /\
        (!n. e n IN ring_carrier
                (subring_generated (laurent_field rational_field)
                   (modular_jq rational_field INSERT
                    IMAGE (laurent_const rational_field)
                          (ring_carrier rational_field))))
        ==> s(ring_sum (laurent_field rational_field) (0..N)
                (\n. ring_mul (laurent_field rational_field) (e n)
                       (ring_pow (laurent_field rational_field)
                          (laurent_qexpand rational_field l
                             (modular_jq rational_field)) n))) =
            ring_sum (laurent_field rational_field) (0..N)
              (\n. ring_mul (laurent_field rational_field)
                     (laurent_qexpand rational_field l (e n))
                     (ring_pow (laurent_field rational_field)
                        (modular_jq rational_field) n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC FIELD_RATIONAL_FIELD THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!n. laurent_qexpand rational_field l
          ((e:num->((1->num)->real)#((1->num)->real)->bool) n) =
        s(e n)`
  ASSUME_TAC THENL
   [GEN_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC FRICKE_AUT_FULL_ADJOIN_JQ_QEXPAND THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `s(laurent_qexpand rational_field l (modular_jq rational_field)) =
    modular_jq rational_field`
  ASSUME_TAC THENL
   [MP_TAC(ASSUME `is_fricke_aut_full l
      (s:(((1->num)->real)#((1->num)->real)->bool)->
         (((1->num)->real)#((1->num)->real)->bool))`) THEN
    REWRITE_TAC[is_fricke_aut_full] THEN
    DISCH_THEN(MP_TAC o SPECL [`l:num`; `1`]) THEN
    ASM_SIMP_TAC[MULT_CLAUSES; ARITH_EQ; LAURENT_QEXPAND_1; MODULAR_JQ];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (RAND_CONV o ONCE_DEPTH_CONV)
    [SYM th]) THEN
  ABBREV_TAC `X = ring_carrier(x0_function_field_full rational_field l)` THEN
  SUBGOAL_THEN `X subfield_of laurent_field rational_field` ASSUME_TAC THENL
   [EXPAND_TAC "X" THEN ASM_SIMP_TAC[X0_FULL_SUBFIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(subring_generated (laurent_field rational_field) X,
                      subring_generated (laurent_field rational_field) X) s`
  ASSUME_TAC THENL
   [EXPAND_TAC "X" THEN ASM_SIMP_TAC[X0_FULL_SUBRING_GENERATED] THEN
    MP_TAC(ASSUME
     `s IN group_carrier
           (galois_group
             (rational_field,x0_function_field_full rational_field l)
             (laurent_const rational_field))`) THEN
    REWRITE_TAC[IN_GALOIS_GROUP; ring_automorphism] THEN
    MESON_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. (e:num->((1->num)->real)#((1->num)->real)->bool) n IN X`
  ASSUME_TAC THENL
   [GEN_TAC THEN MP_TAC(SPEC `n:num` (ASSUME
     `!n. (e:num->((1->num)->real)#((1->num)->real)->bool) n IN
          ring_carrier
           (subring_generated (laurent_field rational_field)
              (modular_jq rational_field INSERT
               IMAGE (laurent_const rational_field)
                     (ring_carrier rational_field)))`)) THEN
    SPEC_TAC(`(e:num->((1->num)->real)#((1->num)->real)->bool) n`,
             `y:((1->num)->real)#((1->num)->real)->bool`) THEN
    REWRITE_TAC[GSYM SUBSET] THEN MATCH_MP_TAC SUBRING_GENERATED_MINIMAL THEN
    ASM_SIMP_TAC[SUBFIELD_IMP_SUBRING_OF] THEN EXPAND_TAC "X" THEN
    REWRITE_TAC[INSERT_SUBSET; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[X0_FULL_MODULAR_JQ] THEN X_GEN_TAC `r:real` THEN
    DISCH_TAC THEN EXPAND_TAC "X" THEN REWRITE_TAC[x0_function_field_full] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
    ASM_SIMP_TAC[LAURENT_CONST; IN_UNION; FUN_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_qexpand rational_field l (modular_jq rational_field) IN X`
  ASSUME_TAC THENL
   [EXPAND_TAC "X" THEN REWRITE_TAC[x0_function_field_full] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
    ASM_SIMP_TAC[LAURENT_QEXPAND; MODULAR_JQ; IN_UNION; IN_ELIM_THM] THEN
    ASM_SMT_TAC[DIVIDES_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(subring_generated (laurent_field rational_field) X) = X`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; SUBFIELD_IMP_SUBRING_OF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. (!n. f n IN X)
        ==> ring_sum (laurent_field rational_field) (0..N) f =
            ring_sum (subring_generated (laurent_field rational_field) X)
              (0..N) f`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[RING_SUM_SUBRING_GENERATED; SUBFIELD_IMP_SUBRING_OF] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN X ==> (s:(((1->num)->real)#((1->num)->real)->bool)->
                      (((1->num)->real)#((1->num)->real)->bool)) x IN X`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o REWRITE_RULE[ring_homomorphism]) THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[IN_SUBFIELD_MUL; IN_SUBFIELD_POW] THEN
  FIRST_ASSUM(fun th ->
    W(MP_TAC o PART_MATCH (lhand o rand)
       (MATCH_MP RING_HOMOMORPHISM_SUM th) o lhand o snd)) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG; IN_SUBFIELD_MUL; IN_SUBFIELD_POW] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `!f. (!n. f n IN X)
        ==> ring_sum (subring_generated (laurent_field rational_field) X)
              (0..N) f =
            ring_sum (laurent_field rational_field) (0..N) f`
  (fun th -> W(fun (asl,w) -> MP_TAC(ISPEC (rand(lhand w)) th))) THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
    ANTS_TAC THENL
     [REWRITE_TAC[o_THM] THEN GEN_TAC THEN
      FIRST_ASSUM(MATCH_MP_TAC o
        SPEC `ring_mul (laurent_field rational_field)
               ((e:num->((1->num)->real)#((1->num)->real)->bool) n)
               (ring_pow (laurent_field rational_field)
                 (laurent_qexpand rational_field l
                   (modular_jq rational_field)) n)`) THEN
      ASM_SIMP_TAC[IN_SUBFIELD_MUL; IN_SUBFIELD_POW];
      DISCH_THEN SUBST1_TAC]] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
  FIRST_ASSUM(fun th ->
    let th' = REWRITE_RULE[ASSUME
      `ring_carrier(subring_generated (laurent_field rational_field) X) = X`;
      CONJUNCT2 SUBRING_GENERATED; RING_POW_SUBRING_GENERATED] in
    ASM_SIMP_TAC[th'(MATCH_MP RING_HOMOMORPHISM_MUL th);
                 th'(MATCH_MP RING_HOMOMORPHISM_POW th); IN_SUBFIELD_POW]) THEN
  ASM_REWRITE_TAC[]);;

(* -------------------------------------------------------------------------- *)
(* Helper: under the hypotheses of MEM_X0_FUNCTION_FIELD_OF_DATA, every       *)
(* Fricke automorphism of the full function field in its Galois group over Q  *)
(* sends f to g (f times d = x, s x = g times s d, cancel s d).               *)
(* -------------------------------------------------------------------------- *)
let FRICKE_AUT_FULL_EQ_OF_DATA = prove
 (`!(k:A ring) (h:real->A) (sg:A->complex) l c f g (FF:complex->complex)
    s.
        field k /\ ring_homomorphism(rational_field,k) h /\ prime l /\
        c IN ring_carrier k /\ ring_order k c = l /\
        (!x. x IN ring_carrier k /\
             (!s. ring_automorphism k s /\
                  (!r. r IN ring_carrier rational_field ==> s(h r) = h r)
                  ==> s x = x)
             ==> ?r. r IN ring_carrier rational_field /\ h r = x) /\
        ring_homomorphism(k,complex_ring) sg /\
        (!r. r IN ring_carrier rational_field ==> sg(h r) = Cx r) /\
        sg c = cexp(Cx(&2) * Cx pi * ii / Cx(&l)) /\
        f IN ring_carrier(laurent_field rational_field) /\
        g IN ring_carrier(laurent_field rational_field) /\
        (!z. z IN upper_halfplane
             ==> ((\m:int. Cx(laurent_coeff rational_field m f) *
                           nome (&1) (Cx(real_of_int m) * z))
                  family_sums (FF z)) (:int)) /\
        (!z. z IN upper_halfplane
             ==> ((\m:int. Cx(laurent_coeff rational_field m g) *
                           nome (&l) (Cx(real_of_int m) * z))
                  family_sums (FF(fractional_linear sl2_s z))) (:int)) /\
        (!A z. A IN congruence_subgroup_0 l /\ z IN upper_halfplane
         ==> FF(fractional_linear A z) = FF z) /\
        s IN group_carrier
              (galois_group
                (rational_field,x0_function_field_full rational_field l)
                (laurent_const rational_field)) /\
        is_fricke_aut_full l s /\
        f IN ring_carrier(x0_function_field_full rational_field l)
        ==> s f = g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `~(c:A = ring_0 k)` ASSUME_TAC THENL
  [DISCH_TAC THEN UNDISCH_TAC `ring_order k (c:A) = l` THEN
   ASM_SIMP_TAC[RING_ORDER_0; FIELD_IMP_NONTRIVIAL_RING]; ALL_TAC] THEN
  MP_TAC FIELD_RATIONAL_FIELD THEN DISCH_TAC THEN
  MP_TAC FIELD_COMPLEX_RING THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(rational_field,complex_ring) ((sg:A->complex) o h)`
  ASSUME_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!B w. B IN congruence_subgroup_0 l /\ w IN upper_halfplane
          ==> eisenstein_e 4
              (fractional_linear (ring_mat2 (&l) (&0) (&0) (&1):mat2)
               (fractional_linear B w)) pow 3 /
              modular_discriminant
                  (fractional_linear (ring_mat2 (&l) (&0) (&0) (&1):mat2)
                   (fractional_linear B w)) =
              eisenstein_e 4
                  (fractional_linear (ring_mat2 (&l) (&0) (&0) (&1):mat2) w)
                  pow 3 /
              modular_discriminant
                  (fractional_linear (ring_mat2 (&l) (&0) (&0) (&1):mat2) w)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`l:num`; `B:mat2`] EXISTS_SL2_HECKE_DIAG_MATRIX_SMUL_EQ) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `B':mat2` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC E4_CUBE_DIV_DISCRIMINANT_SMUL THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[MOEBIUS_HECKE_DIAG_MATRIX] THEN
    MATCH_MP_TAC UHP_CMUL_NUM THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x d. x IN ring_carrier(x0_function_field_full rational_field l) /\
          d IN ring_carrier(x0_function_field_full rational_field l) /\
          ~(d = ring_0(laurent_field rational_field)) /\
          ring_mul (laurent_field rational_field) f d = x /\
          (s:(((1->num)->real)#((1->num)->real)->bool)->
           (((1->num)->real)#((1->num)->real)->bool)) x =
          ring_mul (laurent_field rational_field) g (s d)
          ==> s f = g`
  (LABEL_TAC "cx") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_mul (x0_function_field_full rational_field l) =
      ring_mul (laurent_field rational_field) /\
      ring_0 (x0_function_field_full rational_field l) =
      ring_0 (laurent_field rational_field)`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`rational_field`; `l:num`] X0_FULL_SUBRING_GENERATED) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> ONCE_REWRITE_TAC[SYM th]) THEN
      REWRITE_TAC[SUBRING_GENERATED];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_monomorphism(x0_function_field_full rational_field l,
                        x0_function_field_full rational_field l)
                       (s:(((1->num)->real)#((1->num)->real)->bool)->
           (((1->num)->real)#((1->num)->real)->bool))`
    MP_TAC THENL
     [UNDISCH_TAC
       `(s:(((1->num)->real)#((1->num)->real)->bool)->
           (((1->num)->real)#((1->num)->real)->bool)) IN
        group_carrier
              (galois_group
                (rational_field,x0_function_field_full rational_field l)
                (laurent_const rational_field))` THEN
      REWRITE_TAC[IN_GALOIS_GROUP; ring_automorphism] THEN
      MESON_TAC[RING_ISOMORPHISM_IMP_MONOMORPHISM];
      ALL_TAC] THEN
    REWRITE_TAC[ring_monomorphism] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!y. y IN ring_carrier(x0_function_field_full rational_field l)
          ==> (s:(((1->num)->real)#((1->num)->real)->bool)->
           (((1->num)->real)#((1->num)->real)->bool)) y IN
              ring_carrier(x0_function_field_full rational_field l) /\
              y IN ring_carrier(laurent_field rational_field) /\
              s y IN ring_carrier(laurent_field rational_field)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`rational_field`; `l:num`] X0_FULL_SUBFIELD) THEN
      FIRST_ASSUM(MP_TAC o CONJUNCT1 o REWRITE_RULE[ring_homomorphism]) THEN
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      SMT_TAC[subfield_of; subring_of; SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~((s:(((1->num)->real)#((1->num)->real)->bool)->
           (((1->num)->real)#((1->num)->real)->bool)) d =
        ring_0(laurent_field rational_field))`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_0; RING_0]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul (laurent_field rational_field)
        ((s:(((1->num)->real)#((1->num)->real)->bool)->
           (((1->num)->real)#((1->num)->real)->bool)) f) (s d) = s x`
    ASSUME_TAC THENL
     [EXPAND_TAC "x" THEN CONV_TAC SYM_CONV THEN
      FIRST_ASSUM(MP_TAC o SPECL [`f:((1->num)->real)#((1->num)->real)->bool`;
        `d:((1->num)->real)#((1->num)->real)->bool`] o
        MATCH_MP RING_HOMOMORPHISM_MUL) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_RCANCEL THEN
    MAP_EVERY EXISTS_TAC
     [`laurent_field rational_field`;
       `(s:(((1->num)->real)#((1->num)->real)->bool)->
           (((1->num)->real)#((1->num)->real)->bool)) d`] THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; LAURENT_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!ee:num->((1->num)->real)#((1->num)->real)->bool.
      (!n. ee n IN ring_carrier
             (subring_generated (laurent_field rational_field)
                (modular_jq rational_field INSERT
                 IMAGE (laurent_const rational_field)
                       (ring_carrier rational_field))))
      ==> ring_sum (laurent_field rational_field) (0..l)
            (\n. ring_mul (laurent_field rational_field) (ee n)
                   (ring_pow (laurent_field rational_field)
                      (laurent_qexpand rational_field l
                         (modular_jq rational_field)) n)) IN
          ring_carrier(x0_function_field_full rational_field l)`
  (LABEL_TAC "mem") THENL
   [X_GEN_TAC `ee:num->((1->num)->real)#((1->num)->real)->bool` THEN DISCH_TAC
     THEN
    ABBREV_TAC `X = ring_carrier(x0_function_field_full rational_field l)` THEN
    SUBGOAL_THEN `X subfield_of laurent_field rational_field` ASSUME_TAC THENL
     [EXPAND_TAC "X" THEN ASM_SIMP_TAC[X0_FULL_SUBFIELD]; ALL_TAC] THEN
    SUBGOAL_THEN `!n. (ee:num->((1->num)->real)#((1->num)->real)->bool) n IN X`
      ASSUME_TAC THENL
     [GEN_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
      SPEC_TAC(`(ee:num->((1->num)->real)#((1->num)->real)->bool) n`,
        `y:((1->num)->real)#((1->num)->real)->bool`) THEN
      REWRITE_TAC[GSYM SUBSET] THEN MATCH_MP_TAC SUBRING_GENERATED_MINIMAL THEN
      ASM_SIMP_TAC[SUBFIELD_IMP_SUBRING_OF] THEN EXPAND_TAC "X" THEN
      REWRITE_TAC[INSERT_SUBSET; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[X0_FULL_MODULAR_JQ] THEN X_GEN_TAC `r:real` THEN
      DISCH_TAC THEN EXPAND_TAC "X" THEN
      REWRITE_TAC[x0_function_field_full] THEN
      MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
      ASM_SIMP_TAC[LAURENT_CONST; IN_UNION; FUN_IN_IMAGE];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `laurent_qexpand rational_field l (modular_jq rational_field) IN X`
    ASSUME_TAC THENL
     [EXPAND_TAC "X" THEN REWRITE_TAC[x0_function_field_full] THEN
      MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
      ASM_SIMP_TAC[LAURENT_QEXPAND; MODULAR_JQ; IN_UNION; IN_ELIM_THM] THEN
      ASM_SMT_TAC[DIVIDES_REFL];
      ALL_TAC] THEN
    MATCH_MP_TAC IN_SUBFIELD_SUM THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[IN_SUBFIELD_MUL; IN_SUBFIELD_POW];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `sg:A->complex`; `l:num`; `c:A`;
                 `f:((1->num)->real)#((1->num)->real)->bool`;
                   `g:((1->num)->real)#((1->num)->real)->bool`;
                     `FF:complex->complex`]
    MODULAR_QSLOTS_INTERP_DATA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num->((1->num)->real)#((1->num)->real)->bool`
    (STRIP_ASSUME_TAC o REWRITE_RULE[FORALL_AND_THM])) THEN
  SUBGOAL_THEN
   `!hh z. ((\m:int. Cx(laurent_coeff rational_field m
                         (ring_1 (laurent_field rational_field))) *
                     nome hh (Cx(real_of_int m) * z)) family_sums (Cx(&1)))
            (:int)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    MP_TAC(ISPECL [`hh:real`; `z:complex`] HASSUM_QPARAM_CONST_LAURENT) THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    MATCH_MP_TAC(ONCE_REWRITE_RULE[IMP_CONJ] FAMILY_SUMS_EQ) THEN
    X_GEN_TAC `m:int` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    SUBGOAL_THEN
     `ring_1 (laurent_field complex_ring) =
      laurent_coeffmap (rational_field,complex_ring) ((sg:A->complex) o h)
        (ring_1 (laurent_field rational_field))`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_HOMOMORPHISM_1 THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_LAURENT_COEFFMAP THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`rational_field`; `complex_ring`;
                   `(sg:A->complex) o (h:real->A)`;
                   `ring_1 (laurent_field rational_field)`]
                  LAURENT_COEFFMAP) THEN
    ASM_REWRITE_TAC[RING_1] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th; o_THM]) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC LAURENT_COEFF_IN_CARRIER THEN
    ASM_REWRITE_TAC[RING_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `sg:A->complex`; `l:num`; `c:A`;
                 `ring_1 (laurent_field rational_field)`;
                 `ring_1 (laurent_field rational_field)`;
                 `\z:complex. Cx(&1)`]
    MODULAR_QSLOTS_INTERP_DATA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_1]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e1:num->((1->num)->real)#((1->num)->real)->bool`
    (STRIP_ASSUME_TAC o REWRITE_RULE[FORALL_AND_THM])) THEN
  ABBREV_TAC `x = ring_sum (laurent_field rational_field) (0..l)
            (\n. ring_mul (laurent_field rational_field) (e n)
                   (ring_pow (laurent_field rational_field)
                      (laurent_qexpand rational_field l
                         (modular_jq rational_field)) n))` THEN
  ABBREV_TAC `d = ring_sum (laurent_field rational_field) (0..l)
            (\n. ring_mul (laurent_field rational_field) (e1 n)
                   (ring_pow (laurent_field rational_field)
                      (laurent_qexpand rational_field l
                         (modular_jq rational_field)) n))` THEN
  SUBGOAL_THEN `x IN ring_carrier(x0_function_field_full rational_field l) /\ d
    IN ring_carrier(x0_function_field_full rational_field l)` STRIP_ASSUME_TAC
      THENL
   [CONJ_TAC THENL
     [EXPAND_TAC "x" THEN USE_THEN "mem" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      EXPAND_TAC "d" THEN USE_THEN "mem" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC
   `io = laurent_coeffmap (rational_field,k) (h:real->A) o
         laurent_qexpand rational_field l` THEN
  SUBGOAL_THEN
   `ring_homomorphism(laurent_field rational_field,laurent_field k)
      (io:(((1->num)->real)#((1->num)->real)->bool)->
        (((1->num)->A)#((1->num)->A)->bool))`
  ASSUME_TAC THENL
  [EXPAND_TAC "io" THEN MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
   EXISTS_TAC `laurent_field rational_field` THEN
   ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND;
                RING_HOMOMORPHISM_LAURENT_COEFFMAP];
   ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. laurent_coeffmap (rational_field,k) (h:real->A)
          (laurent_qexpand rational_field l y) =
        (io:(((1->num)->real)#((1->num)->real)->bool)->
          (((1->num)->A)#((1->num)->A)->bool)) y`
  ASSUME_TAC THENL [EXPAND_TAC "io" THEN REWRITE_TAC[o_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `l:num`; `c:A`;
    `f:((1->num)->real)#((1->num)->real)->bool`;
                 `g:((1->num)->real)#((1->num)->real)->bool`;
                   `e:num->((1->num)->real)#((1->num)->real)->bool`]
                     X0_FULL_INTERP_SUM_MUL_DHAT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `l:num`; `c:A`;
                 `ring_1 (laurent_field rational_field)`;
                 `ring_1 (laurent_field rational_field)`;
                 `e1:num->((1->num)->real)#((1->num)->real)->bool`]
                   X0_FULL_INTERP_SUM_MUL_DHAT) THEN
  ASM_REWRITE_TAC[RING_1] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(io:(((1->num)->real)#((1->num)->real)->bool)->
     (((1->num)->A)#((1->num)->A)->bool))
      (ring_1 (laurent_field rational_field)) = ring_1 (laurent_field k)`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_1]; ALL_TAC] THEN
  ABBREV_TAC `D = (ring_product (laurent_field k) ((0..l) DELETE 0)
                  (\m. ring_sub (laurent_field k) (modular_phiconj k l c 0)
                                  (modular_phiconj k l (c:A) m)))` THEN
  SUBGOAL_THEN `D IN ring_carrier(laurent_field (k:A ring))` ASSUME_TAC THENL
  [EXPAND_TAC "D" THEN REWRITE_TAC[RING_PRODUCT]; ALL_TAC] THEN
  SUBGOAL_THEN `~(D = ring_0(laurent_field (k:A ring)))` ASSUME_TAC THENL
  [EXPAND_TAC "D" THEN MATCH_MP_TAC MODULAR_PHICONJ_DIFF_PRODUCT_NONZERO THEN
   ASM_REWRITE_TAC[];
   ALL_TAC] THEN
  SUBGOAL_THEN `(io:(((1->num)->real)#((1->num)->real)->bool)->
    (((1->num)->A)#((1->num)->A)->bool)) d = D` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_MUL_LID]; ALL_TAC] THEN
  SUBGOAL_THEN
   `x IN ring_carrier(laurent_field rational_field) /\
    d IN ring_carrier(laurent_field rational_field)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `l:num`] X0_FULL_SUBFIELD) THEN
    ASM_MESON_TAC[subfield_of; subring_of; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(d = ring_0(laurent_field rational_field))` ASSUME_TAC THENL
  [DISCH_TAC THEN UNDISCH_TAC `~(D = ring_0(laurent_field (k:A ring)))` THEN
   REWRITE_TAC[] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_0];
   ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul (laurent_field rational_field) f d = x`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`laurent_field rational_field`; `laurent_field(k:A ring)`;
                   `io:(((1->num)->real)#((1->num)->real)->bool)->
                     (((1->num)->A)#((1->num)->A)->bool)`]
      FIELD_RING_HOMOMORPHISM_MONOMORPHISM) THEN
    ASM_SIMP_TAC[LAURENT_FIELD; FIELD_IMP_NONTRIVIAL_RING;
                 ring_monomorphism] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_MUL; RING_MUL_LID; MATCH_MP RING_HOMOMORPHISM_MUL (ASSUME
     `ring_homomorphism(laurent_field rational_field,laurent_field k)
        (io:(((1->num)->real)#((1->num)->real)->bool)->
          (((1->num)->A)#((1->num)->A)->bool))`)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(FF1:complex->complex) w.
      vsum (0..l)
        (\n. coeff n
        (ring_sum (poly_ring complex_ring (:1)) (0..l)
         (\i. ring_mul (poly_ring complex_ring (:1))
           (poly_const complex_ring
            (FF1(fractional_linear (if i = 0 then ring_matrix_1 integer_ring
               else ring_matrix_mul integer_ring sl2_s
                   (ring_mat2 (&1) (&(i - 1)) (&0) (&1):mat2))
               w)))
           (ring_product (poly_ring complex_ring (:1)) ((0..l) DELETE i)
             (\j. poly_sub complex_ring (poly_var complex_ring one)
               (poly_const complex_ring
                (eisenstein_e 4
                 (fractional_linear (ring_mat2 (&l) (&0) (&0) (&1):mat2)
                  (fractional_linear (if j = 0
                  then ring_matrix_1 integer_ring
                  else ring_matrix_mul integer_ring sl2_s
                      (ring_mat2 (&1) (&(j - 1)) (&0) (&1):mat2))
                  w)) pow 3 /
                 modular_discriminant
                     (fractional_linear (ring_mat2 (&l) (&0) (&0) (&1):mat2)
                      (fractional_linear (if j = 0
                   then ring_matrix_1 integer_ring
                  else ring_matrix_mul integer_ring sl2_s
                      (ring_mat2 (&1) (&(j - 1)) (&0) (&1):mat2))
                  w)))))))) *
             (eisenstein_e 4
              (fractional_linear (ring_mat2 (&l) (&0) (&0) (&1):mat2) w)
              pow 3 /
         modular_discriminant
             (fractional_linear (ring_mat2 (&l) (&0) (&0) (&1):mat2) w))
             pow n)
             =
      FF1 w *
      ring_product complex_ring ((0..l) DELETE 0)
         (\m. ring_sub complex_ring
               (eisenstein_e 4
                (fractional_linear (ring_mat2 (&l) (&0) (&0) (&1):mat2) w)
                pow 3 /
                modular_discriminant
                    (fractional_linear (ring_mat2 (&l) (&0) (&0) (&1):mat2) w))
               (eisenstein_e 4
                (fractional_linear (ring_mat2 (&l) (&0) (&0) (&1):mat2)
                 (fractional_linear (if m = 0
                 then ring_matrix_1 integer_ring
                else ring_matrix_mul integer_ring sl2_s
                    (ring_mat2 (&1) (&(m - 1)) (&0) (&1):mat2))
                w)) pow 3 /
                modular_discriminant
                    (fractional_linear (ring_mat2 (&l) (&0) (&0) (&1):mat2)
                     (fractional_linear (if m = 0 then
                  ring_matrix_1 integer_ring
                else ring_matrix_mul integer_ring sl2_s
                    (ring_mat2 (&1) (&(m - 1)) (&0) (&1):mat2))
                w))))`
  (LABEL_TAC "vs") THENL
   [REPEAT GEN_TAC THEN
    ABBREV_TAC `P = (ring_sum (poly_ring complex_ring (:1)) (0..l)
         (\i. ring_mul (poly_ring complex_ring (:1))
           (poly_const complex_ring
            (FF1(fractional_linear (if i = 0 then ring_matrix_1 integer_ring
               else ring_matrix_mul integer_ring sl2_s
                   (ring_mat2 (&1) (&(i - 1)) (&0) (&1):mat2))
               w)))
           (ring_product (poly_ring complex_ring (:1)) ((0..l) DELETE i)
             (\j. poly_sub complex_ring (poly_var complex_ring one)
               (poly_const complex_ring
                (eisenstein_e 4
                 (fractional_linear (ring_mat2 (&l) (&0) (&0) (&1):mat2)
                  (fractional_linear (if j = 0
                  then ring_matrix_1 integer_ring
                  else ring_matrix_mul integer_ring sl2_s
                      (ring_mat2 (&1) (&(j - 1)) (&0) (&1):mat2))
                  w)) pow 3 /
                 modular_discriminant
                     (fractional_linear (ring_mat2 (&l) (&0) (&0) (&1):mat2)
                      (fractional_linear (if j = 0
                   then ring_matrix_1 integer_ring
                  else ring_matrix_mul integer_ring sl2_s
                      (ring_mat2 (&1) (&(j - 1)) (&0) (&1):mat2))
                  w))))))))` THEN
    SUBGOAL_THEN
     `(P:(1->num)->complex) IN ring_carrier(poly_ring complex_ring (:1))`
    ASSUME_TAC THENL
     [EXPAND_TAC "P" THEN REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
    MP_TAC(ISPECL [`complex_ring`; `P:(1->num)->complex`;
                   `(eisenstein_e 4
                     (fractional_linear (ring_mat2 (&l) (&0) (&0) (&1):mat2) w)
                         pow
                         3 /
         modular_discriminant
             (fractional_linear (ring_mat2 (&l) (&0) (&0) (&1):mat2) w))`;
         `l:num`]
           POLY_EVAL_COEFF) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN CONJ_TAC THENL
       [UNDISCH_TAC
         `(P:(1->num)->complex) IN ring_carrier(poly_ring complex_ring (:1))`
        THEN SIMP_TAC[POLY_RING_CLAUSES; IN_ELIM_THM];
        EXPAND_TAC "P" THEN MATCH_MP_TAC POLY_INTERP_DEG_LE THEN
        REWRITE_TAC[FINITE_NUMSEG; CARD_NUMSEG; SUB_0; LE_REFL;
                    COMPLEX_RING_CLAUSES; IN_UNIV]];
      ALL_TAC] THEN
    SIMP_TAC[COMPLEX_RING_SUM; FINITE_NUMSEG; COMPLEX_RING_CLAUSES;
             COMPLEX_RING_POW] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN EXPAND_TAC "P" THEN
    MP_TAC(ISPECL
     [`complex_ring`; `0..l`;
      `\i. FF1(fractional_linear (if i = 0 then ring_matrix_1 integer_ring
           else ring_matrix_mul integer_ring sl2_s
               (ring_mat2 (&1) (&(i - 1)) (&0) (&1):mat2))
           w):complex`;
      `\m.
          (eisenstein_e 4
           (fractional_linear (ring_mat2 (&l) (&0) (&0) (&1):mat2)
            (fractional_linear (if m = 0 then
        ring_matrix_1 integer_ring
           else ring_matrix_mul integer_ring sl2_s
               (ring_mat2 (&1) (&(m - 1)) (&0) (&1):mat2))
           w)) pow 3 /
         modular_discriminant
             (fractional_linear (ring_mat2 (&l) (&0) (&0) (&1):mat2)
              (fractional_linear (if m = 0 then ring_matrix_1 integer_ring
           else ring_matrix_mul integer_ring sl2_s
               (ring_mat2 (&1) (&(m - 1)) (&0) (&1):mat2))
           w)))`; `0`]
     POLY_INTERP_EVAL_NODE) THEN
    REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG; LE_0; COMPLEX_RING_CLAUSES; IN_UNIV;
                FRACTIONAL_LINEAR_ID] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. (e:num->((1->num)->real)#((1->num)->real)->bool) n IN
     ring_carrier(laurent_field rational_field) /\
        (e1:num->((1->num)->real)#((1->num)->real)->bool) n IN
          ring_carrier(laurent_field rational_field)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_CARRIER_SUBRING_GENERATED_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n A w. A IN group_carrier modular_group /\ w IN upper_halfplane
            ==> coeff n
        (ring_sum (poly_ring complex_ring (:1)) (0..l)
         (\i. ring_mul (poly_ring complex_ring (:1))
           (poly_const complex_ring
            (FF(fractional_linear (if i = 0 then ring_matrix_1 integer_ring
               else ring_matrix_mul integer_ring sl2_s
                   (ring_mat2 (&1) (&(i - 1)) (&0) (&1):mat2))
               (fractional_linear A w))))
           (ring_product (poly_ring complex_ring (:1)) ((0..l) DELETE i)
             (\j. poly_sub complex_ring (poly_var complex_ring one)
               (poly_const complex_ring
                (eisenstein_e 4
                 (fractional_linear (ring_mat2 (&l) (&0) (&0) (&1):mat2)
                  (fractional_linear (if j = 0
                  then ring_matrix_1 integer_ring
                  else ring_matrix_mul integer_ring sl2_s
                      (ring_mat2 (&1) (&(j - 1)) (&0) (&1):mat2))
                  (fractional_linear A w))) pow 3 /
                 modular_discriminant
                     (fractional_linear (ring_mat2 (&l) (&0) (&0) (&1):mat2)
                      (fractional_linear (if j = 0
                   then ring_matrix_1 integer_ring
                  else ring_matrix_mul integer_ring sl2_s
                      (ring_mat2 (&1) (&(j - 1)) (&0) (&1):mat2))
                  (fractional_linear A w))))))))) =
                coeff n
        (ring_sum (poly_ring complex_ring (:1)) (0..l)
         (\i. ring_mul (poly_ring complex_ring (:1))
           (poly_const complex_ring
            (FF(fractional_linear (if i = 0 then ring_matrix_1 integer_ring
               else ring_matrix_mul integer_ring sl2_s
                   (ring_mat2 (&1) (&(i - 1)) (&0) (&1):mat2))
               w)))
           (ring_product (poly_ring complex_ring (:1)) ((0..l) DELETE i)
             (\j. poly_sub complex_ring (poly_var complex_ring one)
               (poly_const complex_ring
                (eisenstein_e 4
                 (fractional_linear (ring_mat2 (&l) (&0) (&0) (&1):mat2)
                  (fractional_linear (if j = 0
                  then ring_matrix_1 integer_ring
                  else ring_matrix_mul integer_ring sl2_s
                      (ring_mat2 (&1) (&(j - 1)) (&0) (&1):mat2))
                  w)) pow 3 /
                 modular_discriminant
                     (fractional_linear (ring_mat2 (&l) (&0) (&0) (&1):mat2)
                      (fractional_linear (if j = 0
                   then ring_matrix_1 integer_ring
                  else ring_matrix_mul integer_ring sl2_s
                      (ring_mat2 (&1) (&(j - 1)) (&0) (&1):mat2))
                  w))))))))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`l:num`; `FF:complex->complex`;
      `\w.
          (eisenstein_e 4
           (fractional_linear (ring_mat2 (&l) (&0) (&0) (&1):mat2) w)
           pow
           3 /
       modular_discriminant
           (fractional_linear (ring_mat2 (&l) (&0) (&0) (&1):mat2) w))`;
      `A:mat2`; `w:complex`; `n:num`]
     MODULAR_COSETINTERP_COEFF_SL2Z_INVARIANT) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n A w. A IN group_carrier modular_group /\ w IN upper_halfplane
            ==> coeff n
        (ring_sum (poly_ring complex_ring (:1)) (0..l)
         (\i. ring_mul (poly_ring complex_ring (:1))
           (poly_const complex_ring (Cx(&1)))
           (ring_product (poly_ring complex_ring (:1)) ((0..l) DELETE i)
             (\j. poly_sub complex_ring (poly_var complex_ring one)
               (poly_const complex_ring
                (eisenstein_e 4
                 (fractional_linear (ring_mat2 (&l) (&0) (&0) (&1):mat2)
                  (fractional_linear (if j = 0
                  then ring_matrix_1 integer_ring
                  else ring_matrix_mul integer_ring sl2_s
                      (ring_mat2 (&1) (&(j - 1)) (&0) (&1):mat2))
                  (fractional_linear A w))) pow 3 /
                 modular_discriminant
                     (fractional_linear (ring_mat2 (&l) (&0) (&0) (&1):mat2)
                      (fractional_linear (if j = 0
                   then ring_matrix_1 integer_ring
                  else ring_matrix_mul integer_ring sl2_s
                      (ring_mat2 (&1) (&(j - 1)) (&0) (&1):mat2))
                  (fractional_linear A w))))))))) =
                coeff n
        (ring_sum (poly_ring complex_ring (:1)) (0..l)
         (\i. ring_mul (poly_ring complex_ring (:1))
           (poly_const complex_ring (Cx(&1)))
           (ring_product (poly_ring complex_ring (:1)) ((0..l) DELETE i)
             (\j. poly_sub complex_ring (poly_var complex_ring one)
               (poly_const complex_ring
                (eisenstein_e 4
                 (fractional_linear (ring_mat2 (&l) (&0) (&0) (&1):mat2)
                  (fractional_linear (if j = 0
                  then ring_matrix_1 integer_ring
                  else ring_matrix_mul integer_ring sl2_s
                      (ring_mat2 (&1) (&(j - 1)) (&0) (&1):mat2))
                  w)) pow 3 /
                 modular_discriminant
                     (fractional_linear (ring_mat2 (&l) (&0) (&0) (&1):mat2)
                      (fractional_linear (if j = 0
                   then ring_matrix_1 integer_ring
                  else ring_matrix_mul integer_ring sl2_s
                      (ring_mat2 (&1) (&(j - 1)) (&0) (&1):mat2))
                  w))))))))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`l:num`; `\z:complex. Cx(&1)`;
      `\w.
          (eisenstein_e 4
           (fractional_linear (ring_mat2 (&l) (&0) (&0) (&1):mat2) w)
           pow
           3 /
       modular_discriminant
           (fractional_linear (ring_mat2 (&l) (&0) (&0) (&1):mat2) w))`;
      `A:mat2`; `w:complex`; `n:num`]
     MODULAR_COSETINTERP_COEFF_SL2Z_INVARIANT) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "vs" (fun th -> ASSUME_TAC(ISPEC `FF:complex->complex` th) THEN
    ASSUME_TAC(REWRITE_RULE[COMPLEX_MUL_LID]
      (ISPEC `\z:complex. Cx(&1)` th))) THEN
  SUBGOAL_THEN
   `(s:(((1->num)->real)#((1->num)->real)->bool)->
     (((1->num)->real)#((1->num)->real)->bool)) x =
    ring_mul (laurent_field rational_field) g (s d)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:num`; `s:(((1->num)->real)#((1->num)->real)->bool)->
     (((1->num)->real)#((1->num)->real)->bool)`;
       `e:num->((1->num)->real)#((1->num)->real)->bool`; `l:num`]
      FRICKE_AUT_FULL_INTERP_SUM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`l:num`; `s:(((1->num)->real)#((1->num)->real)->bool)->
      (((1->num)->real)#((1->num)->real)->bool)`;
        `e1:num->((1->num)->real)#((1->num)->real)->bool`; `l:num`]
      FRICKE_AUT_FULL_INTERP_SUM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC MODULAR_QSLOTS_S_SUM_EQ_MUL THEN
    MAP_EVERY EXISTS_TAC
     [`\n w. coeff n
      (ring_sum (poly_ring complex_ring (:1)) (0..l)
       (\i. ring_mul (poly_ring complex_ring (:1))
         (poly_const complex_ring
          (FF(fractional_linear (if i = 0 then ring_matrix_1 integer_ring
             else ring_matrix_mul integer_ring sl2_s
                 (ring_mat2 (&1) (&(i - 1)) (&0) (&1):mat2))
             w)))
         (ring_product (poly_ring complex_ring (:1)) ((0..l) DELETE i)
           (\j. poly_sub complex_ring (poly_var complex_ring one)
             (poly_const complex_ring
              (eisenstein_e 4
               (fractional_linear (ring_mat2 (&l) (&0) (&0) (&1):mat2)
                (fractional_linear (if j = 0 then
                ring_matrix_1 integer_ring
                else ring_matrix_mul integer_ring sl2_s
                    (ring_mat2 (&1) (&(j - 1)) (&0) (&1):mat2))
                w)) pow 3 /
               modular_discriminant
                   (fractional_linear (ring_mat2 (&l) (&0) (&0) (&1):mat2)
                    (fractional_linear (if j = 0 then
                 ring_matrix_1 integer_ring
                else ring_matrix_mul integer_ring sl2_s
                    (ring_mat2 (&1) (&(j - 1)) (&0) (&1):mat2))
                w))))))))`;
      `\n w. coeff n
      (ring_sum (poly_ring complex_ring (:1)) (0..l)
       (\i. ring_mul (poly_ring complex_ring (:1))
         (poly_const complex_ring (Cx(&1)))
         (ring_product (poly_ring complex_ring (:1)) ((0..l) DELETE i)
           (\j. poly_sub complex_ring (poly_var complex_ring one)
             (poly_const complex_ring
              (eisenstein_e 4
               (fractional_linear (ring_mat2 (&l) (&0) (&0) (&1):mat2)
                (fractional_linear (if j = 0 then
                ring_matrix_1 integer_ring
                else ring_matrix_mul integer_ring sl2_s
                    (ring_mat2 (&1) (&(j - 1)) (&0) (&1):mat2))
                w)) pow 3 /
               modular_discriminant
                   (fractional_linear (ring_mat2 (&l) (&0) (&0) (&1):mat2)
                    (fractional_linear (if j = 0 then
                 ring_matrix_1 integer_ring
                else ring_matrix_mul integer_ring sl2_s
                    (ring_mat2 (&1) (&(j - 1)) (&0) (&1):mat2))
                w))))))))`;
      `FF:complex->complex`;
      `\w. ring_product complex_ring ((0..l) DELETE 0)
       (\m. ring_sub complex_ring
             (eisenstein_e 4
              (fractional_linear (ring_mat2 (&l) (&0) (&0) (&1):mat2) w)
              pow 3 /
              modular_discriminant
                  (fractional_linear (ring_mat2 (&l) (&0) (&0) (&1):mat2) w))
             (eisenstein_e 4
              (fractional_linear (ring_mat2 (&l) (&0) (&0) (&1):mat2)
               (fractional_linear (if m = 0 then
               ring_matrix_1 integer_ring
              else ring_matrix_mul integer_ring sl2_s
                  (ring_mat2 (&1) (&(m - 1)) (&0) (&1):mat2))
              w)) pow 3 /
              modular_discriminant
                  (fractional_linear (ring_mat2 (&l) (&0) (&0) (&1):mat2)
                   (fractional_linear (if m = 0 then
                ring_matrix_1 integer_ring
              else ring_matrix_mul integer_ring sl2_s
                  (ring_mat2 (&1) (&(m - 1)) (&0) (&1):mat2))
              w))))`] THEN
    REWRITE_TAC[] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "cx" MATCH_MP_TAC THEN
  MAP_EVERY EXISTS_TAC [`x:((1->num)->real)#((1->num)->real)->bool`;
    `d:((1->num)->real)#((1->num)->real)->bool`] THEN
  ASM_REWRITE_TAC[]);;

(* -------------------------------------------------------------------------- *)
(* FRICKE_INVOLUTION_FULL_EQ_OF_HASSUM_OF_GAMMA0_INVARIANT (l prime; the     *)
(* field elements of x0_function_field_full rational_field l are Laurent     *)
(* series over Q; q-expansions at the cusps as family_sums of the            *)
(* coefficients times nome, as in                                            *)
(* MEM_MODULAR_FUNCTION_FIELD_OF_HASSUM_OF_GAMMA0_INVARIANT): the full       *)
(* Fricke involution sends f to g.                                           *)
(* -------------------------------------------------------------------------- *)
let FRICKE_INVOLUTION_FULL_EQ_OF_HASSUM_OF_GAMMA0_INVARIANT = prove
 (`!l f g (FF:complex->complex).
        prime l /\
        f IN ring_carrier(laurent_field rational_field) /\
        g IN ring_carrier(laurent_field rational_field) /\
        (!z. z IN upper_halfplane
             ==> ((\m:int. Cx(laurent_coeff rational_field m f) *
                           nome (&1) (Cx(real_of_int m) * z))
                  family_sums (FF z)) (:int)) /\
        (!z. z IN upper_halfplane
             ==> ((\m:int. Cx(laurent_coeff rational_field m g) *
                           nome (&l) (Cx(real_of_int m) * z))
                  family_sums (FF(fractional_linear sl2_s z))) (:int)) /\
        (!A z. A IN congruence_subgroup_0 l /\ z IN upper_halfplane
         ==> FF(fractional_linear A z) = FF z) /\
        f IN ring_carrier(x0_function_field_full rational_field l)
        ==> fricke_involution_full l f = g`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  MP_TAC(SPEC `l:num` G0R_CYCLO_FACTS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`subfield_generated complex_ring {cexp(Cx(&2) * Cx pi * ii / Cx(&l))}`;
    `Cx`; `I:complex->complex`; `l:num`;
    `cexp(Cx(&2) * Cx pi * ii / Cx(&l))`;
    `f:((1->num)->real)#((1->num)->real)->bool`;
    `g:((1->num)->real)#((1->num)->real)->bool`;
    `FF:complex->complex`; `fricke_involution_full l`]
   FRICKE_AUT_FULL_EQ_OF_DATA) THEN
  ASM_SIMP_TAC[I_THM; RING_HOMOMORPHISM_RATIONAL_SUBFIELD_GENERATED_CX;
               RING_HOMOMORPHISM_SUBFIELD_INCLUSION;
               NUMBER_FIELD_IMP_FIELD; FRICKE_INVOLUTION_FULL_GALOIS;
               IS_FRICKE_AUT_FULL_FRICKE_INVOLUTION_FULL_PRIME] THEN
  X_GEN_TAC `x:complex` THEN STRIP_TAC THEN
  MATCH_MP_TAC CYCLOTOMIC_SUBFIELD_FIXED_RATIONAL THEN
  EXISTS_TAC `l:num` THEN ASM_REWRITE_TAC[]);;

prioritize_real();;

the_interface := modcurve_frickefullqexp_saved_interface;;
