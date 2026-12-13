(* ========================================================================= *)
(* Membership of the q-expansion of a Gamma0(l)-invariant function in the    *)
(* function field of X0(l): the interpolation sum of the Laurent slots of    *)
(* f, g over the conjugates of j, descent of its coefficients, its           *)
(* SL2(Z)-invariant coset form, and f as a quotient of two elements of       *)
(* the function field (the difference product of the conjugates is           *)
(* nonzero).                                                                 *)
(* General lemmas are top-level theorems.                                    *)
(*                                                                           *)
(* No new definitions, overloads or infix. Numeral priority: num, pinned     *)
(* after the needs; the interface is restored at the end.                    *)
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
needs "FLT/modcurve_laurent.ml";;
needs "FLT/modcurve_jq.ml";;
needs "FLT/modcurve_qparam.ml";;
needs "FLT/modcurve_phigen.ml";;
needs "FLT/modcurve_phigenconj.ml";;
needs "FLT/modcurve_jqsum.ml";;
needs "FLT/modcurve_x0.ml";;
needs "FLT/mf_gamma0counts.ml";;
needs "FLT/modcurve_phigensum.ml";;
needs "FLT/modcurve_phigendesc.ml";;
needs "FLT/mf_cyclorational.ml";;
needs "FLT/mf_esinj.ml";;
needs "FLT/modcurve_jqintegral.ml";;

let modcurve_jqfield_saved_interface = !the_interface;;

prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The interpolation sum of H over the nodes Y, evaluated at a node Y(j),    *)
(* is H(j) times the product of the differences Y(j) - Y(m), m <> j.         *)
(* ------------------------------------------------------------------------- *)

let POLY_INTERP_EVAL_NODE = prove
 (`!(r:A ring) (k:K->bool) (H:K->A) (Y:K->A) j.
        FINITE k /\ j IN k /\
        (!i. i IN k ==> H i IN ring_carrier r /\ Y i IN ring_carrier r)
        ==> poly_eval r
              (ring_sum (poly_ring r (:1)) k
                 (\i. ring_mul (poly_ring r (:1)) (poly_const r (H i))
                        (ring_product (poly_ring r (:1)) (k DELETE i)
                           (\m. poly_sub r (poly_var r one)
                                           (poly_const r (Y m))))))
              (Y j) =
            ring_mul r (H j)
              (ring_product r (k DELETE j) (\m. ring_sub r (Y j) (Y m)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(Y:K->A) j IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. m IN k
        ==> poly_sub r (poly_var r one) (poly_const r ((Y:K->A) m)) IN
              ring_carrier(poly_ring r (:1)) /\
            poly_eval r (poly_sub r (poly_var r one) (poly_const r (Y m)))
              (Y j) = ring_sub r (Y j) (Y m)`
  (LABEL_TAC "pt") THENL
   [ASM_SIMP_TAC[POLY_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV;
                 RING_POLYNOMIAL_SUB; RING_POLYNOMIAL_VAR;
                 RING_POLYNOMIAL_CONST; POLY_EVAL_SUB; POLY_EVAL_VAR;
                 POLY_EVAL_CONST];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `(:1)`; `(Y:K->A) j`]
    RING_HOMOMORPHISM_POLY_EVAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "ev") THEN
  SUBGOAL_THEN
   `!i. i IN k
        ==> ring_mul (poly_ring r (:1)) (poly_const r ((H:K->A) i))
              (ring_product (poly_ring r (:1)) (k DELETE i)
                 (\m. poly_sub r (poly_var r one)
                                 (poly_const r ((Y:K->A) m)))) IN
            ring_carrier(poly_ring r (:1)) /\
            poly_eval r
              (ring_mul (poly_ring r (:1)) (poly_const r (H i))
                 (ring_product (poly_ring r (:1)) (k DELETE i)
                    (\m. poly_sub r (poly_var r one) (poly_const r (Y m)))))
              (Y j) =
            ring_mul r (H i)
              (ring_product r (k DELETE i) (\m. ring_sub r (Y j) (Y m)))`
  (LABEL_TAC "tm") THENL
   [X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(H:K->A) i IN ring_carrier r` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL; RING_PRODUCT; POLY_CONST] THEN
    USE_THEN "ev" (fun th ->
      ASM_SIMP_TAC[BETA_RULE(MATCH_MP RING_HOMOMORPHISM_MUL th);
                   RING_PRODUCT; POLY_CONST]) THEN
    ASM_SIMP_TAC[POLY_EVAL_CONST] THEN AP_TERM_TAC THEN
    USE_THEN "ev" (fun th ->
      W(MP_TAC o PART_MATCH (lhand o rand)
        (BETA_RULE(MATCH_MP RING_HOMOMORPHISM_PRODUCT th)) o lhand o snd)) THEN
    ASM_SIMP_TAC[FINITE_DELETE; IN_DELETE] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC RING_PRODUCT_EQ THEN
    ASM_SIMP_TAC[o_THM; IN_DELETE];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) POLY_EVAL_RING_SUM o lhand o snd) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `ring_sum r k
      (\i. if i = j
           then ring_mul r ((H:K->A) j)
                  (ring_product r (k DELETE j)
                     (\m. ring_sub r ((Y:K->A) j) (Y m)))
           else ring_0 r)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_product r (k DELETE i) (\m. ring_sub r ((Y:K->A) j) (Y m)) =
      ring_0 r` SUBST1_TAC THENL
     [MATCH_MP_TAC RING_PRODUCT_ZERO THEN EXISTS_TAC `j:K` THEN
      ASM_SIMP_TAC[FINITE_DELETE; IN_DELETE; RING_SUB_REFL] THEN
      ASM_MESON_TAC[];
      MATCH_MP_TAC RING_MUL_RZERO THEN ASM_SMT_TAC[]];
    ASM_SIMP_TAC[RING_SUM_DELTA; RING_MUL; RING_PRODUCT] THEN
    ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A ring homomorphism maps the coefficients of an interpolation sum to      *)
(* those of the interpolation sum of the images.                             *)
(* ------------------------------------------------------------------------- *)

let POLY_INTERP_COEFF_HOMOMORPHISM = prove
 (`!(r:A ring) (r':B ring) (h:A->B) (k:K->bool) (H:K->A) (Y:K->A) n.
        ring_homomorphism(r,r') h /\ FINITE k /\
        (!i. i IN k ==> H i IN ring_carrier r /\ Y i IN ring_carrier r)
        ==> h(coeff n (ring_sum (poly_ring r (:1)) k
                 (\i. ring_mul (poly_ring r (:1)) (poly_const r (H i))
                        (ring_product (poly_ring r (:1)) (k DELETE i)
                           (\m. poly_sub r (poly_var r one)
                                           (poly_const r (Y m))))))) =
            coeff n (ring_sum (poly_ring r' (:1)) k
                 (\i. ring_mul (poly_ring r' (:1)) (poly_const r' (h(H i)))
                        (ring_product (poly_ring r' (:1)) (k DELETE i)
                           (\m. poly_sub r' (poly_var r' one)
                                            (poly_const r' (h(Y m)))))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!p:(1->num)->A. (h:A->B)(coeff n p) = coeff n (h o p)`
   (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[coeff; o_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `r':B ring`; `h:A->B`; `(:1)`]
    RING_HOMOMORPHISM_POLY_RINGS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "ph") THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier r
        ==> (h:A->B) o (poly_const r a:(1->num)->A) =
            (poly_const r' (h a):(1->num)->B)`
  (LABEL_TAC "hc") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM; o_THM; poly_const] THEN
    GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[RING_HOMOMORPHISM_0];
    ALL_TAC] THEN
  AP_TERM_TAC THEN
  USE_THEN "ph" (fun th -> W(MP_TAC o PART_MATCH (lhand o rand)
     (BETA_RULE(MATCH_MP RING_HOMOMORPHISM_SUM th)) o lhand o snd)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_PRODUCT; POLY_CONST];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM] THEN
  USE_THEN "ph" (fun th -> W(MP_TAC o PART_MATCH (lhand o rand)
     (BETA_RULE(MATCH_MP RING_HOMOMORPHISM_MUL th)) o lhand o snd)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_PRODUCT; POLY_CONST]; DISCH_THEN SUBST1_TAC] THEN
  BINOP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  USE_THEN "ph" (fun th -> W(MP_TAC o PART_MATCH (lhand o rand)
     (BETA_RULE(MATCH_MP RING_HOMOMORPHISM_PRODUCT th)) o lhand o snd)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_DELETE; IN_DELETE; POLY_RING_CLAUSES; IN_ELIM_THM;
                 SUBSET_UNIV; RING_POLYNOMIAL_SUB; RING_POLYNOMIAL_VAR;
                 RING_POLYNOMIAL_CONST];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `m:K` THEN
  REWRITE_TAC[IN_DELETE; o_THM] THEN STRIP_TAC THEN
  MATCH_MP_TAC POLY_X_SUB_CONST_HOMOMORPHISM_COMPOSE THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* An interpolation sum is unchanged by permuting its index set.             *)
(* ------------------------------------------------------------------------- *)

let POLY_INTERP_PERMUTES = prove
 (`!(r:A ring) (k:K->bool) (p:K->K) (H:K->A) (Y:K->A).
        p permutes k
        ==> ring_sum (poly_ring r (:1)) k
              (\i. ring_mul (poly_ring r (:1)) (poly_const r (H(p i)))
                     (ring_product (poly_ring r (:1)) (k DELETE i)
                        (\m. poly_sub r (poly_var r one)
                                        (poly_const r (Y(p m)))))) =
            ring_sum (poly_ring r (:1)) k
              (\i. ring_mul (poly_ring r (:1)) (poly_const r (H i))
                     (ring_product (poly_ring r (:1)) (k DELETE i)
                        (\m. poly_sub r (poly_var r one)
                                        (poly_const r (Y m)))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    GEN_REWRITE_TAC RAND_CONV [MATCH_MP RING_SUM_PERMUTE th]) THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM] THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `k DELETE (p:K->K) i = IMAGE p (k DELETE i)` SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN
    W(MP_TAC o PART_MATCH (lhand o rand) IMAGE_DELETE_INJ o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_MESON_TAC[PERMUTES_INJECTIVE]; DISCH_THEN SUBST1_TAC] THEN
    ASM_MESON_TAC[PERMUTES_IMAGE];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_PRODUCT_IMAGE o rand o snd) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[PERMUTES_INJECTIVE]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[o_DEF]);;

(* ------------------------------------------------------------------------- *)
(* Realizations of the slots A, B by q-series give a realization of the      *)
(* coefficients of their interpolation sum.                                  *)
(* ------------------------------------------------------------------------- *)

let HASSUM_QPARAM_POLY_COEFF_INTERP = prove
 (`!(h:real) (s:K->bool) A B (f:K->complex->complex) g.
        &0 < h /\ FINITE s /\
        (!i. i IN s
             ==> A i IN ring_carrier(laurent_field complex_ring) /\
                 B i IN ring_carrier(laurent_field complex_ring)) /\
        (!i z. i IN s /\ z IN upper_halfplane
               ==> ((\m:int. laurent_coeff complex_ring m (A i) *
                             nome h (Cx(real_of_int m) * z))
                    family_sums (f i z)) (:int)) /\
        (!i z. i IN s /\ z IN upper_halfplane
               ==> ((\m:int. laurent_coeff complex_ring m (B i) *
                             nome h (Cx(real_of_int m) * z))
                    family_sums (g i z)) (:int))
        ==> !n z.
              z IN upper_halfplane
              ==> ((\m:int.
                      laurent_coeff complex_ring m
                       (coeff n
                         (ring_sum
                           (poly_ring (laurent_field complex_ring) (:1)) s
                           (\i. ring_mul
                                  (poly_ring (laurent_field complex_ring) (:1))
                                  (poly_const (laurent_field complex_ring)
                                     (A i))
                                  (ring_product
                                    (poly_ring (laurent_field complex_ring)
                                       (:1))
                                    (s DELETE i)
                                    (\j. poly_sub (laurent_field complex_ring)
                                          (poly_var
                                            (laurent_field complex_ring) one)
                                          (poly_const
                                            (laurent_field complex_ring)
                                            (B j))))))) *
                      nome h (Cx(real_of_int m) * z)) family_sums (coeff n
                           (ring_sum (poly_ring complex_ring (:1)) s
                             (\i. ring_mul (poly_ring complex_ring (:1))
                                    (poly_const complex_ring (f i z))
                                    (ring_product (poly_ring complex_ring (:1))
                                       (s DELETE i)
                                       (\j. poly_sub complex_ring
                                              (poly_var complex_ring one)
                                              (poly_const complex_ring
                                                 (g j z)))))))) (:int)`,
  let lemsum = prove
   (`!(h:real) (s:K->bool).
      FINITE s
      ==> !(X:K->((1->num)->complex)#((1->num)->complex)->bool)
           (FS:K->complex->complex).
            (!i. i IN s ==> X i IN ring_carrier(laurent_field complex_ring)) /\
            (!i z. i IN s /\ z IN upper_halfplane
                   ==> ((\m:int. laurent_coeff complex_ring m (X i) *
                                 nome h (Cx(real_of_int m) * z))
                        family_sums (FS i z)) (:int))
            ==> !z. z IN upper_halfplane
                    ==> ((\m:int. laurent_coeff complex_ring m
                                    (ring_sum (laurent_field complex_ring)
                                       s X) *
                                  nome h (Cx(real_of_int m) * z))
                         family_sums (ring_sum complex_ring s (\i. FS i z)))
                         (:int)`,
    GEN_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [REWRITE_TAC[RING_SUM_CLAUSES; HASSUM_QPARAM_CONST_LAURENT;
                  COMPLEX_RING_CLAUSES];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`x:K`; `s:K->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
    REPEAT GEN_TAC THEN REWRITE_TAC[IN_INSERT] THEN STRIP_TAC THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(X:K->((1->num)->complex)#((1->num)->complex)->bool) x IN
      ring_carrier(laurent_field complex_ring)`
    ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUM_CLAUSES; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    MP_TAC(ISPECL
     [`h:real`;
      `(X:K->((1->num)->complex)#((1->num)->complex)->bool) x`;
      `ring_sum (laurent_field complex_ring) s
         (X:K->((1->num)->complex)#((1->num)->complex)->bool)`;
      `(FS:K->complex->complex) x`;
      `\z. ring_sum complex_ring s (\i. (FS:K->complex->complex) i z)`]
     HASSUM_QPARAM_ADD_LAURENT) THEN
    REWRITE_TAC[RING_SUM] THEN ANTS_TAC THENL
     [CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN CONJ_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      REMOVE_THEN "ih" MATCH_MP_TAC THEN ASM_MESON_TAC[];
      DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[]]) in
  let lemm = prove
   (`!(r:B ring) a p.
        a IN ring_carrier r /\ ring_polynomial r p
        ==> ring_polynomial r
              (ring_mul (poly_ring r (:1)) (poly_const r a) p) /\
            !n. coeff n (ring_mul (poly_ring r (:1)) (poly_const r a) p) =
                ring_mul r a (coeff n p)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[POLY_RING_CLAUSES] THEN
    ASM_SIMP_TAC[RING_POLYNOMIAL_MUL; RING_POLYNOMIAL_CONST; POLY_MUL_CONST;
                 coeff])
  and lemp = prove
   (`!(r:B ring) (s:K->bool) g.
        ring_polynomial r (ring_product (poly_ring r (:1)) s g)`,
    REPEAT GEN_TAC THEN
    MP_TAC(ISPECL [`poly_ring (r:B ring) (:1)`; `s:K->bool`;
                   `g:K->(1->num)->B`] RING_PRODUCT) THEN
    SIMP_TAC[POLY_RING_CLAUSES; IN_ELIM_THM]) in
  let lemc = prove
   (`!(h:real) (s:K->bool) A (f:K->complex->complex)
      (Q:K->(1->num)->((1->num)->complex)#((1->num)->complex)->bool)
      (QC:K->complex->(1->num)->complex).
        &0 < h /\ FINITE s /\
        (!i. i IN s ==> A i IN ring_carrier(laurent_field complex_ring)) /\
        (!i z. i IN s /\ z IN upper_halfplane
               ==> ((\m:int. laurent_coeff complex_ring m (A i) *
                             nome h (Cx(real_of_int m) * z))
                    family_sums (f i z)) (:int)) /\
        (!i. i IN s ==> ring_polynomial (laurent_field complex_ring) (Q i)) /\
        (!i z. i IN s ==> ring_polynomial complex_ring (QC i z)) /\
        (!i n z. i IN s /\ z IN upper_halfplane
                 ==> ((\m:int. laurent_coeff complex_ring m (coeff n (Q i)) *
                               nome h (Cx(real_of_int m) * z))
                      family_sums (coeff n (QC i z))) (:int))
        ==> !n z.
              z IN upper_halfplane
              ==> ((\m:int.
                      laurent_coeff complex_ring m
                       (coeff n
                         (ring_sum
                           (poly_ring (laurent_field complex_ring) (:1)) s
                           (\i. ring_mul
                                  (poly_ring (laurent_field complex_ring) (:1))
                                  (poly_const (laurent_field complex_ring)
                                     (A i)) (Q i)))) *
                      nome h (Cx(real_of_int m) * z)) family_sums (coeff n
                         (ring_sum (poly_ring complex_ring (:1)) s
                           (\i. ring_mul (poly_ring complex_ring (:1))
                                  (poly_const complex_ring (f i z))
                                      (QC i z)))))
                   (:int)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    X_GEN_TAC `n:num` THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) COEFF_POLY_SUM o
      rand o lhand o body o rand o rator o rator o snd) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[lemm]; DISCH_THEN SUBST1_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) COEFF_POLY_SUM o rand o rator o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[lemm; COMPLEX_RING_CLAUSES; IN_UNIV];
      DISCH_THEN SUBST1_TAC] THEN
    BETA_TAC THEN SUBGOAL_THEN
     `ring_sum (laurent_field complex_ring) (s:K->bool)
        (\i. coeff n (ring_mul (poly_ring (laurent_field complex_ring) (:1))
                        (poly_const (laurent_field complex_ring) (A i))
                        (Q i))) =
      ring_sum (laurent_field complex_ring) s
        (\i. ring_mul (laurent_field complex_ring) (A i) (coeff n (Q i))) /\
      ring_sum complex_ring s
        (\i. coeff n (ring_mul (poly_ring complex_ring (:1))
                        (poly_const complex_ring ((f:K->complex->complex) i z))
                        ((QC:K->complex->(1->num)->complex) i z))) =
      ring_sum complex_ring s (\i. f i z * coeff n (QC i z))`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [CONJ_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN
      ASM_SIMP_TAC[lemm; COMPLEX_RING_CLAUSES; IN_UNIV];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`h:real`; `s:K->bool`] lemsum) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`\i:K. ring_mul (laurent_field complex_ring) (A i) (coeff n (Q i))`;
      `\i z. (f:K->complex->complex) i z *
             coeff n ((QC:K->complex->(1->num)->complex) i z)`]) THEN
    REWRITE_TAC[ETA_AX] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MUL THEN
        ASM_SMT_TAC[RING_POLYNOMIAL_COEFF];
        ALL_TAC] THEN
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL
       [`h:real`; `(A:K->((1->num)->complex)#((1->num)->complex)->bool) i`;
        `coeff n ((Q:K->(1->num)->
                 ((1->num)->complex)#((1->num)->complex)->bool) i)`;
        `(f:K->complex->complex) i`;
        `\z. coeff n ((QC:K->complex->(1->num)->complex) i z)`]
       HASSUM_QPARAM_MUL_LAURENT) THEN
      ANTS_TAC THENL
       [ASM_SMT_TAC[RING_POLYNOMIAL_COEFF];
        DISCH_THEN(MP_TAC o SPEC `z':complex`) THEN ASM_REWRITE_TAC[]];
      DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[]]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC lemc THEN ASM_SIMP_TAC[lemp] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `(s:K->bool) DELETE i`;
                 `B:K->((1->num)->complex)#((1->num)->complex)->bool`;
                 `g:K->complex->complex`] HASSUM_QPARAM_POLY_COEFF_PRODUCT) THEN
  ASM_SIMP_TAC[FINITE_DELETE; IN_DELETE] THEN
  DISCH_THEN(MP_TAC o SPECL [`n:num`; `z:complex`]) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The coefficients of the interpolation sum of the Laurent slots of f, g    *)
(* over the conjugates of j are fixed by the twist by c.                     *)
(* ------------------------------------------------------------------------- *)

let LAURENT_QSLOTS_INTERP_COEFF_QTWIST = prove
 (`!(k:A ring) (h:real->A) l c f g n.
        field k /\ ring_homomorphism(rational_field,k) h /\ prime l /\
        c IN ring_carrier k /\ ring_order k c = l /\
        f IN ring_carrier(laurent_field rational_field) /\
        g IN ring_carrier(laurent_field rational_field)
        ==> laurent_qtwist k c
              (coeff n (ring_sum (poly_ring (laurent_field k) (:1)) (0..l)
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
                                     (modular_phiconj k l c m))))))) =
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
                                     (modular_phiconj k l c m))))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~((l:num) = 0)` ASSUME_TAC THENL
  [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `~(c:A = ring_0 k)` ASSUME_TAC THENL
  [DISCH_TAC THEN UNDISCH_TAC `ring_order k (c:A) = l` THEN
   ASM_SIMP_TAC[RING_ORDER_0; FIELD_IMP_NONTRIVIAL_RING]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow k (c:A) l = ring_1 k` ASSUME_TAC THENL
  [ASM_MESON_TAC[RING_POW_RING_ORDER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_coeffmap (rational_field,k) (h:real->A) f IN
    ring_carrier(laurent_field k) /\
    laurent_coeffmap (rational_field,k) h g IN ring_carrier(laurent_field k)`
  STRIP_ASSUME_TAC THENL
  [ASM_SIMP_TAC[LAURENT_COEFFMAP; FIELD_RATIONAL_FIELD]; ALL_TAC] THEN
  ABBREV_TAC
   `HS = \i. if i = 0
             then laurent_qexpand k l (laurent_coeffmap (rational_field,k) h f)
             else laurent_qtwist k (ring_pow k c (i - 1))
                    (laurent_coeffmap (rational_field,k) (h:real->A) g)` THEN
  SUBGOAL_THEN
   `!i. (if i = 0
         then laurent_qexpand k l (laurent_coeffmap (rational_field,k) h f)
         else laurent_qtwist k (ring_pow k c (i - 1))
                (laurent_coeffmap (rational_field,k) (h:real->A) g)) =
        (HS:num->(((1->num)->A)#((1->num)->A)->bool)) i`
  (fun th -> REWRITE_TAC[th]) THENL
  [EXPAND_TAC "HS" THEN REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!i. (HS:num->(((1->num)->A)#((1->num)->A)->bool)) i IN
                    ring_carrier(laurent_field k)`
  ASSUME_TAC THENL
  [GEN_TAC THEN EXPAND_TAC "HS" THEN REWRITE_TAC[] THEN COND_CASES_TAC THEN
   ASM_SIMP_TAC[LAURENT_QEXPAND; LAURENT_COEFF_QTWIST; RING_POW;
                INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
   ALL_TAC] THEN
  ABBREV_TAC
   `p = \i. if i = 0 then 0
            else SUC(if i - 1 < l then ((i - 1) + 1) MOD l else i - 1)` THEN
  SUBGOAL_THEN `p permutes (0..l)` ASSUME_TAC THENL
  [EXPAND_TAC "p" THEN
   MP_TAC(MATCH_MP PERMUTES_NUMSEG_SUC_LIFT (SPEC `l:num` PERMUTES_CYCLIC)) THEN
   REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i <= l ==> laurent_qtwist k c (HS i) = HS(p i) /\
                   laurent_qtwist k c (modular_phiconj k l c i) =
                   modular_phiconj k l (c:A) (p i)`
  ASSUME_TAC THENL
  [X_GEN_TAC `i:num` THEN DISCH_TAC THEN EXPAND_TAC "HS" THEN
   EXPAND_TAC "p" THEN REWRITE_TAC[] THEN ASM_CASES_TAC `(i:num) = 0` THENL
   [ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[LAURENT_QTWIST_QEXPAND; GSYM RING_POW_POW; RING_POW_ONE;
                 LAURENT_QTWIST_1; MODULAR_PHICONJ_0; MODULAR_JQ;
                 MULT_EQ_0];
    ALL_TAC] THEN
   FIRST_X_ASSUM(X_CHOOSE_THEN `b:num` SUBST_ALL_TAC o
     MATCH_MP (MESON[num_CASES] `~(i = 0) ==> ?b. i = SUC b`)) THEN
   SUBGOAL_THEN `(b:num) < l` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
   ASM_REWRITE_TAC[NOT_SUC; SUC_SUB1] THEN
   ASM_SIMP_TAC[LAURENT_QTWIST_QTWIST; RING_POW; MODULAR_PHICONJ_SUC;
                MODULAR_JQ; INTEGRAL_DOMAIN_POW_EQ_0;
                FIELD_IMP_INTEGRAL_DOMAIN] THEN
   REWRITE_TAC[GSYM(CONJUNCT2 ring_pow); ADD1] THEN
   ASM_CASES_TAC `(b:num) + 1 = l` THEN
   ASM_SIMP_TAC[MOD_REFL; MOD_LT; ring_pow;
                ARITH_RULE `(b:num) < l /\ ~(b + 1 = l) ==> b + 1 < l`];
   ALL_TAC] THEN
  MP_TAC(ISPECL
   [`laurent_field(k:A ring)`; `laurent_field(k:A ring)`;
    `laurent_qtwist k (c:A)`; `0..l`;
    `HS:num->(((1->num)->A)#((1->num)->A)->bool)`;
    `modular_phiconj k l (c:A)`; `n:num`] POLY_INTERP_COEFF_HOMOMORPHISM) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QTWIST; FINITE_NUMSEG;
               MODULAR_PHICONJ_IN_CARRIER] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`laurent_field(k:A ring)`; `0..l`; `p:num->num`;
    `HS:num->(((1->num)->A)#((1->num)->A)->bool)`;
    `modular_phiconj k l (c:A)`] POLY_INTERP_PERMUTES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  AP_TERM_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN
  X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_NUMSEG; LE_0] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[] THEN AP_TERM_TAC THEN MATCH_MP_TAC RING_PRODUCT_EQ THEN
  REWRITE_TAC[IN_DELETE; IN_NUMSEG; LE_0] THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The same coefficients are fixed by the coefficient map of a ring          *)
(* endomorphism fixing the image of the rationals.                           *)
(* ------------------------------------------------------------------------- *)

let LAURENT_QSLOTS_INTERP_COEFF_COEFFMAP = prove
 (`!(k:A ring) (h:real->A) l c f g s n.
        field k /\ ring_homomorphism(rational_field,k) h /\ prime l /\
        c IN ring_carrier k /\ ring_order k c = l /\
        f IN ring_carrier(laurent_field rational_field) /\
        g IN ring_carrier(laurent_field rational_field) /\
        ring_homomorphism(k,k) s /\
        (!r. r IN ring_carrier rational_field ==> s(h r) = h r)
        ==> laurent_coeffmap (k,k) s
              (coeff n (ring_sum (poly_ring (laurent_field k) (:1)) (0..l)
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
                                     (modular_phiconj k l c m))))))) =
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
                                     (modular_phiconj k l c m))))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~((l:num) = 0)` ASSUME_TAC THENL
  [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `~(c:A = ring_0 k)` ASSUME_TAC THENL
  [DISCH_TAC THEN UNDISCH_TAC `ring_order k (c:A) = l` THEN
   ASM_SIMP_TAC[RING_ORDER_0; FIELD_IMP_NONTRIVIAL_RING]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow k (c:A) l = ring_1 k` ASSUME_TAC THENL
  [ASM_MESON_TAC[RING_POW_RING_ORDER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_coeffmap (rational_field,k) (h:real->A) f IN
    ring_carrier(laurent_field k) /\
    laurent_coeffmap (rational_field,k) h g IN ring_carrier(laurent_field k)`
  STRIP_ASSUME_TAC THENL
  [ASM_SIMP_TAC[LAURENT_COEFFMAP; FIELD_RATIONAL_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier(laurent_field rational_field)
        ==> laurent_coeffmap (k,k) (s:A->A)
              (laurent_coeffmap (rational_field,k) (h:real->A) x) =
            laurent_coeffmap (rational_field,k) h x`
  ASSUME_TAC THENL
  [REPEAT STRIP_TAC THEN MATCH_MP_TAC LAURENT_COEFF_EQ THEN
   EXISTS_TAC `k:A ring` THEN
   ASM_SIMP_TAC[LAURENT_COEFFMAP; FIELD_RATIONAL_FIELD;
                LAURENT_COEFF_IN_CARRIER];
   ALL_TAC] THEN
  ABBREV_TAC
   `HS = \i. if i = 0
             then laurent_qexpand k l (laurent_coeffmap (rational_field,k) h f)
             else laurent_qtwist k (ring_pow k c (i - 1))
                    (laurent_coeffmap (rational_field,k) (h:real->A) g)` THEN
  SUBGOAL_THEN
   `!i. (if i = 0
         then laurent_qexpand k l (laurent_coeffmap (rational_field,k) h f)
         else laurent_qtwist k (ring_pow k c (i - 1))
                (laurent_coeffmap (rational_field,k) (h:real->A) g)) =
        (HS:num->(((1->num)->A)#((1->num)->A)->bool)) i`
  (fun th -> REWRITE_TAC[th]) THENL
  [EXPAND_TAC "HS" THEN REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!i. (HS:num->(((1->num)->A)#((1->num)->A)->bool)) i IN
                    ring_carrier(laurent_field k)`
  ASSUME_TAC THENL
  [GEN_TAC THEN EXPAND_TAC "HS" THEN REWRITE_TAC[] THEN COND_CASES_TAC THEN
   ASM_SIMP_TAC[LAURENT_QEXPAND; LAURENT_COEFF_QTWIST; RING_POW;
                INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
   ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:num`; `c:A`; `s:A->A`]
    RING_HOMOMORPHISM_PRIMROOT_PERMUTES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num->num` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `p = \i. if i = 0 then 0 else SUC((e:num->num)(i - 1))` THEN
  SUBGOAL_THEN `p permutes (0..l)` ASSUME_TAC THENL
  [EXPAND_TAC "p" THEN ASM_SIMP_TAC[PERMUTES_NUMSEG_SUC_LIFT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i <= l ==> laurent_coeffmap (k,k) s (HS i) = HS(p i) /\
                   laurent_coeffmap (k,k) s (modular_phiconj k l c i) =
                   modular_phiconj k l (c:A) (p i)`
  ASSUME_TAC THENL
  [X_GEN_TAC `i:num` THEN DISCH_TAC THEN EXPAND_TAC "HS" THEN
   EXPAND_TAC "p" THEN REWRITE_TAC[] THEN ASM_CASES_TAC `(i:num) = 0` THENL
   [ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[LAURENT_COEFFMAP_QEXPAND; MODULAR_PHICONJ_0;
                 MODULAR_JQ_COEFFMAP_QEXPAND; MULT_EQ_0];
    ALL_TAC] THEN
   FIRST_X_ASSUM(X_CHOOSE_THEN `b:num` SUBST_ALL_TAC o
     MATCH_MP (MESON[num_CASES] `~(i = 0) ==> ?b. i = SUC b`)) THEN
   SUBGOAL_THEN `(b:num) < l` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
   ASM_REWRITE_TAC[NOT_SUC; SUC_SUB1] THEN
   ASM_SIMP_TAC[LAURENT_COEFFMAP_QTWIST; MODULAR_PHICONJ_SUC;
                MODULAR_JQ_COEFFMAP; MODULAR_JQ; RING_POW;
                INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
   ALL_TAC] THEN
  MP_TAC(ISPECL
   [`laurent_field(k:A ring)`; `laurent_field(k:A ring)`;
    `laurent_coeffmap (k,k) (s:A->A)`; `0..l`;
    `HS:num->(((1->num)->A)#((1->num)->A)->bool)`;
    `modular_phiconj k l (c:A)`; `n:num`] POLY_INTERP_COEFF_HOMOMORPHISM) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_COEFFMAP; FINITE_NUMSEG;
               MODULAR_PHICONJ_IN_CARRIER] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`laurent_field(k:A ring)`; `0..l`; `p:num->num`;
    `HS:num->(((1->num)->A)#((1->num)->A)->bool)`;
    `modular_phiconj k l (c:A)`] POLY_INTERP_PERMUTES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  AP_TERM_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN
  X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_NUMSEG; LE_0] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[] THEN AP_TERM_TAC THEN MATCH_MP_TAC RING_PRODUCT_EQ THEN
  REWRITE_TAC[IN_DELETE; IN_NUMSEG; LE_0] THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* If the fixed elements of k are rational, every coefficient of the         *)
(* interpolation sum is the coefficient map of the q-expansion of a          *)
(* rational Laurent series.                                                  *)
(* ------------------------------------------------------------------------- *)

let LAURENT_QSLOTS_INTERP_COEFF_DESCENDS = prove
 (`!(k:A ring) (h:real->A) l c f g n.
        field k /\ ring_homomorphism(rational_field,k) h /\ prime l /\
        c IN ring_carrier k /\ ring_order k c = l /\
        (!x. x IN ring_carrier k /\
             (!s. ring_automorphism k s /\
                  (!r. r IN ring_carrier rational_field ==> s(h r) = h r)
                  ==> s x = x)
             ==> ?r. r IN ring_carrier rational_field /\ h r = x) /\
        f IN ring_carrier(laurent_field rational_field) /\
        g IN ring_carrier(laurent_field rational_field)
        ==> ?e. e IN ring_carrier(laurent_field rational_field) /\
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
                  (laurent_qexpand rational_field l e)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~((l:num) = 0)` ASSUME_TAC THENL
  [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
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
  SUBGOAL_THEN `coeff n P IN ring_carrier(laurent_field (k:A ring))`
  ASSUME_TAC THENL
  [SUBGOAL_THEN `P IN ring_carrier(poly_ring (laurent_field (k:A ring)) (:1))`
   MP_TAC THENL
   [EXPAND_TAC "P" THEN REWRITE_TAC[RING_SUM];
    ALL_TAC] THEN
   REWRITE_TAC[POLY_RING; IN_ELIM_THM; ring_polynomial; ring_powerseries;
               coeff] THEN MESON_TAC[];
   ALL_TAC] THEN
  SUBGOAL_THEN `laurent_qtwist k c (coeff n P) = coeff n (P:(1->num)->
                 ((1->num)->A)#((1->num)->A)->bool)`
  ASSUME_TAC THENL
  [EXPAND_TAC "P" THEN MATCH_MP_TAC LAURENT_QSLOTS_INTERP_COEFF_QTWIST THEN
   ASM_REWRITE_TAC[];
   ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. ring_homomorphism(k,k) s /\
        (!r. r IN ring_carrier rational_field ==> s((h:real->A) r) = h r)
        ==> laurent_coeffmap (k,k) s (coeff n P) = coeff n P`
  ASSUME_TAC THENL
  [REPEAT STRIP_TAC THEN EXPAND_TAC "P" THEN
   MATCH_MP_TAC LAURENT_QSLOTS_INTERP_COEFF_COEFFMAP THEN
   ASM_REWRITE_TAC[];
   ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A`; `l:num`;
                 `coeff n P:((1->num)->A)#((1->num)->A)->bool`]
     LAURENT_QTWIST_FIXED_QEXPAND) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:((1->num)->A)#((1->num)->A)->bool`
    STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!s. ring_automorphism k s /\
        (!r. r IN ring_carrier rational_field ==> s((h:real->A) r) = h r)
        ==> laurent_coeffmap (k,k) s w = w`
  ASSUME_TAC THENL
  [REPEAT STRIP_TAC THEN
   SUBGOAL_THEN `ring_homomorphism(k,k) (s:A->A)` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_AUTOMORPHISM_IMP_ENDOMORPHISM; ring_endomorphism];
    ALL_TAC] THEN
   SUBGOAL_THEN
    `laurent_coeffmap (k,k) (s:A->A) w IN ring_carrier(laurent_field k)`
   ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `s:A->A`]
      RING_HOMOMORPHISM_LAURENT_COEFFMAP) THEN
    ASM_REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
   MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `s:A->A`; `l:num`;
                  `w:((1->num)->A)#((1->num)->A)->bool`]
     LAURENT_COEFFMAP_QEXPAND) THEN
   ASM_SIMP_TAC[] THEN DISCH_TAC THEN
   MATCH_MP_TAC LAURENT_QEXPAND_INJECTIVE THEN
   MAP_EVERY EXISTS_TAC [`k:A ring`; `l:num`] THEN
   ASM_REWRITE_TAC[];
   ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`;
                 `w:((1->num)->A)#((1->num)->A)->bool`]
    LAURENT_COEFFMAP_RANGE_OF_FIXED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `G:((1->num)->real)#((1->num)->real)->bool`
    STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `G:((1->num)->real)#((1->num)->real)->bool` THEN
  ASM_SIMP_TAC[LAURENT_COEFFMAP_QEXPAND; FIELD_RATIONAL_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* For Gamma0(l)-invariant FF and GG the coefficients of the                 *)
(* interpolation sum of FF over the nodes GG at the l + 1 coset              *)
(* representatives are SL2(Z)-invariant.                                     *)
(* ------------------------------------------------------------------------- *)

let MODULAR_COSETINTERP_COEFF_SL2Z_INVARIANT = prove
 (`!l (FF:complex->complex) (GG:complex->complex) A z n.
        prime l /\
        (!B w. B IN congruence_subgroup_0 l /\ w IN upper_halfplane
         ==> FF(fractional_linear B w) = FF w) /\
        (!B w. B IN congruence_subgroup_0 l /\ w IN upper_halfplane
         ==> GG(fractional_linear B w) = GG w) /\
        A IN group_carrier modular_group /\ z IN upper_halfplane
        ==> coeff n (ring_sum (poly_ring complex_ring (:1)) (0..l)
              (\i. ring_mul (poly_ring complex_ring (:1))
                     (poly_const complex_ring
                       (FF(fractional_linear
                           (if i = 0 then ring_matrix_1 integer_ring
                                   else ring_matrix_mul integer_ring sl2_s
                                       (ring_mat2 (&1) (&(i - 1)) (&0) (&1)))
                                  (fractional_linear A z))))
                     (ring_product (poly_ring complex_ring (:1))
                        ((0..l) DELETE i)
                        (\m. poly_sub complex_ring (poly_var complex_ring one)
                               (poly_const complex_ring
                                 (GG(fractional_linear
                                     (if m = 0 then ring_matrix_1 integer_ring
                                      else ring_matrix_mul integer_ring sl2_s
                                             (ring_mat2 (&1) (&(m - 1)) (&0)
                                                 (&1)))
                                     (fractional_linear A z)))))))) =
            coeff n (ring_sum (poly_ring complex_ring (:1)) (0..l)
              (\i. ring_mul (poly_ring complex_ring (:1))
                     (poly_const complex_ring
                       (FF(fractional_linear
                           (if i = 0 then ring_matrix_1 integer_ring
                                   else ring_matrix_mul integer_ring sl2_s
                                       (ring_mat2 (&1) (&(i - 1)) (&0) (&1)))
                                  z)))
                     (ring_product (poly_ring complex_ring (:1))
                        ((0..l) DELETE i)
                        (\m. poly_sub complex_ring (poly_var complex_ring one)
                               (poly_const complex_ring
                                 (GG(fractional_linear
                                     (if m = 0 then ring_matrix_1 integer_ring
                                      else ring_matrix_mul integer_ring sl2_s
                                             (ring_mat2 (&1) (&(m - 1)) (&0)
                                                 (&1)))
                                     z)))))))`,
  REPEAT STRIP_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `!i.
       (if i =
        0 then ring_matrix_1 integer_ring else ring_matrix_mul integer_ring
            sl2_s (ring_mat2 (&1) (&(i - 1)) (&0) (&1):mat2))
        IN group_carrier modular_group`
  ASSUME_TAC THENL
   [GEN_TAC THEN COND_CASES_TAC THEN
    SIMP_TAC[MAT2_ID_IN_SL2Z; MAT2_MUL_IN_SL2Z; MAT2_S_IN_SL2Z;
             MODULAR_GROUP_TRANSLATION];
    ALL_TAC] THEN
  MP_TAC(SPECL [`l:num`; `A:mat2`] EXISTS_PERM_GAMMA0_COSET_REPS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num->num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `{i:num | i <= l} = 0..l` SUBST_ALL_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_NUMSEG; LE_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!Q:complex->complex.
        (!B w. B IN congruence_subgroup_0 l /\ w IN upper_halfplane
         ==> Q(fractional_linear B w) = Q w)
        ==> !i. i <= l
                ==>
                Q(fractional_linear (if i = 0 then ring_matrix_1 integer_ring
                               else ring_matrix_mul integer_ring sl2_s
                                   (ring_mat2 (&1) (&(i - 1)) (&0) (&1):mat2))
                              (fractional_linear A z)) =
                    Q(fractional_linear
                      (if e i = 0 then ring_matrix_1 integer_ring
                               else ring_matrix_mul integer_ring sl2_s
                                      (ring_mat2 (&1) (&((e:num->num) i - 1))
                                       (&0) (&1):mat2))
                              z)`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    ABBREV_TAC
     `Rj = if i = 0 then ring_matrix_1 integer_ring
           else ring_matrix_mul integer_ring sl2_s
               (ring_mat2 (&1) (&(i - 1)) (&0) (&1):mat2)` THEN
    ABBREV_TAC
     `Rk = if e i = 0 then ring_matrix_1 integer_ring
           else ring_matrix_mul integer_ring sl2_s
               (ring_mat2 (&1) (&((e:num->num) i - 1)) (&0) (&1):mat2)` THEN
    SUBGOAL_THEN `Rj IN group_carrier modular_group /\
        Rk IN group_carrier modular_group` STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["Rj"; "Rk"] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `ring_matrix_mul integer_ring
        (ring_matrix_mul integer_ring
         (ring_matrix_mul integer_ring (Rj:mat2) A) (mat2_adj Rk)) Rk =
                  ring_matrix_mul integer_ring Rj A`
    ASSUME_TAC THENL
     [REWRITE_TAC[GSYM INTEGER_MATRIX_MUL_ASSOC] THEN
      UNDISCH_TAC `Rk IN group_carrier modular_group` THEN
      SIMP_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM; MAT2_MUL_ADJ_LEFT;
               INTEGER_MATRIX_MUL_RID];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM MOEBIUS_SL2Z_MUL] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN
     `ring_matrix_mul integer_ring (ring_matrix_mul integer_ring Rj (A:mat2))
         (mat2_adj Rk) IN group_carrier modular_group`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[GAMMA0_SUBSET_SL2Z; SUBSET]; ALL_TAC] THEN
    ASM_SIMP_TAC[MOEBIUS_SL2Z_MUL] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `Rk IN group_carrier modular_group` THEN
    SIMP_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM; INT_LT_01];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`complex_ring`; `0..l`; `e:num->num`;
    `\i. (FF:complex->complex)
           (fractional_linear (if i = 0 then ring_matrix_1 integer_ring
                     else ring_matrix_mul integer_ring sl2_s
                         (ring_mat2 (&1) (&(i - 1)) (&0) (&1):mat2)) z)`;
    `\i. (GG:complex->complex)
           (fractional_linear (if i = 0 then ring_matrix_1 integer_ring
                     else ring_matrix_mul integer_ring sl2_s
                         (ring_mat2 (&1) (&(i - 1)) (&0) (&1):mat2)) z)`]
   POLY_INTERP_PERMUTES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC RING_SUM_EQ THEN
  X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_NUMSEG; LE_0] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[] THEN AP_TERM_TAC THEN MATCH_MP_TAC RING_PRODUCT_EQ THEN
  REWRITE_TAC[IN_DELETE; IN_NUMSEG; LE_0] THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The embedded coefficients of the descended interpolation sum realize      *)
(* the coefficients of the coset interpolation sum of FF over the            *)
(* conjugates of j at height 1.                                              *)
(* ------------------------------------------------------------------------- *)

let MODULAR_QSLOTS_HASSUM_COSETINTERP_COEFF = prove
 (`!(k:A ring) (h:real->A) (sg:A->complex) l c f g (FF:complex->complex)
    e n z.
        field k /\ ring_homomorphism(rational_field,k) h /\ prime l /\
        c IN ring_carrier k /\ ring_order k c = l /\
        ring_homomorphism(k,complex_ring) sg /\
        (!r. r IN ring_carrier rational_field ==> sg(h r) = Cx r) /\
        sg c = cexp(Cx(&2) * Cx pi * ii / Cx(&l)) /\
        f IN ring_carrier(laurent_field rational_field) /\
        g IN ring_carrier(laurent_field rational_field) /\
        e IN ring_carrier(laurent_field rational_field) /\
        (!z. z IN upper_halfplane
             ==> ((\m:int. Cx(laurent_coeff rational_field m f) *
                           nome (&1) (Cx(real_of_int m) * z))
                  family_sums (FF z)) (:int)) /\
        (!z. z IN upper_halfplane
             ==> ((\m:int. Cx(laurent_coeff rational_field m g) *
                           nome (&l) (Cx(real_of_int m) * z))
                  family_sums (FF(fractional_linear sl2_s z))) (:int)) /\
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
          (laurent_qexpand rational_field l e) /\
        z IN upper_halfplane
        ==> ((\m:int. Cx(laurent_coeff rational_field m e) *
                      nome (&1) (Cx(real_of_int m) * z))
             family_sums
                 (coeff n (ring_sum (poly_ring complex_ring (:1)) (0..l)
                (\i. ring_mul (poly_ring complex_ring (:1))
                       (poly_const complex_ring
                         (FF(fractional_linear
                             (if i = 0 then ring_matrix_1 integer_ring
                                     else ring_matrix_mul integer_ring sl2_s
                                            (ring_mat2 (&1) (&(i - 1)) (&0)
                                                (&1)))
                                    z)))
                       (ring_product (poly_ring complex_ring (:1))
                          ((0..l) DELETE i)
                          (\j. poly_sub complex_ring
                           (poly_var complex_ring one)
                                 (poly_const complex_ring
                                   (eisenstein_e 4
                                    (fractional_linear
                                     (ring_mat2 (&l) (&0) (&0) (&1))
                                     (fractional_linear
                                      (if j = 0 then ring_matrix_1 integer_ring
                                               else ring_matrix_mul
                                                   integer_ring sl2_s
                                                      (ring_mat2 (&1)
                                                          (&(j - 1)) (&0)
                                                              (&1)))
                                              z)) pow 3 /
                                    modular_discriminant
                                        (fractional_linear
                                            (ring_mat2 (&l) (&0) (&0) (&1))
                                     (fractional_linear
                                      (if j = 0 then ring_matrix_1 integer_ring
                                               else ring_matrix_mul
                                                   integer_ring sl2_s
                                                      (ring_mat2 (&1)
                                                          (&(j - 1)) (&0)
                                                              (&1)))
                                              z)))))))))) (:int)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  MP_TAC FIELD_COMPLEX_RING THEN DISCH_TAC THEN
  MP_TAC FIELD_RATIONAL_FIELD THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `modular_jq complex_ring IN ring_carrier(laurent_field complex_ring)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[MODULAR_JQ]; ALL_TAC] THEN
  SUBGOAL_THEN `modular_jq (k:A ring) IN ring_carrier(laurent_field k)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[MODULAR_JQ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(rational_field,complex_ring) ((sg:A->complex) o h)`
  ASSUME_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE]; ALL_TAC] THEN
  SUBGOAL_THEN `~(c = ring_0 (k:A ring))` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `ring_order k (c:A) = l` THEN
    ASM_SIMP_TAC[RING_ORDER_0; FIELD_IMP_NONTRIVIAL_RING]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!r. r IN ring_carrier rational_field ==> (h:real->A) r IN ring_carrier k`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ring_homomorphism(rational_field,k) (h:real->A)` THEN
    SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  ABBREV_TAC
   `SL = \i. if i = 0
             then laurent_qexpand k l
                    (laurent_coeffmap (rational_field,k) (h:real->A) f)
             else laurent_qtwist k (ring_pow k c (i - 1))
                    (laurent_coeffmap (rational_field,k) h g)` THEN
  ABBREV_TAC
   `R = \i. if i = 0 then ring_matrix_1 integer_ring
            else ring_matrix_mul integer_ring sl2_s
                (ring_mat2 (&1) (&(i - 1)) (&0) (&1):mat2)` THEN
  SUBGOAL_THEN
   `!i. (if i = 0 then ring_matrix_1 integer_ring
         else ring_matrix_mul integer_ring sl2_s
             (ring_mat2 (&1) (&(i - 1)) (&0) (&1):mat2)) = R i`
   (fun th -> REWRITE_TAC[th]) THENL
   [EXPAND_TAC "R" THEN REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. (if i = 0
         then laurent_qexpand k l
                (laurent_coeffmap (rational_field,k) (h:real->A) f)
         else laurent_qtwist k (ring_pow k c (i - 1))
                (laurent_coeffmap (rational_field,k) h g)) =
        (SL:num->((1->num)->A)#((1->num)->A)->bool) i`
   (fun th -> REWRITE_TAC[th] THEN
              RULE_ASSUM_TAC(fun a -> let c = concl a in
                if is_eq c && is_var(rhs c) then a
                else REWRITE_RULE[th] a)) THENL
   [EXPAND_TAC "SL" THEN REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_coeffmap (rational_field,k) (h:real->A) f IN
    ring_carrier(laurent_field k) /\
    laurent_coeffmap (rational_field,k) h g IN
    ring_carrier(laurent_field k) /\
    laurent_coeffmap (rational_field,k) h e IN ring_carrier(laurent_field k)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[LAURENT_COEFFMAP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. (SL:num->((1->num)->A)#((1->num)->A)->bool) i IN
        ring_carrier(laurent_field k)`
  ASSUME_TAC THENL
   [EXPAND_TAC "SL" THEN GEN_TAC THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[LAURENT_QEXPAND; LAURENT_COEFF_QTWIST; RING_POW;
                 INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i w. w IN upper_halfplane
          ==> ((\m:int. laurent_coeff complex_ring m
                          (laurent_coeffmap (k,complex_ring) (sg:A->complex)
                             (SL i)) *
                        nome (&l) (Cx(real_of_int m) * w))
               family_sums (FF(fractional_linear ((R:num->mat2) i) w))) (:int)`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN STRUCT_CASES_TAC(SPEC `i:num` num_CASES) THENL
     [X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
      MAP_EVERY EXPAND_TAC ["R"; "SL"] THEN
      REWRITE_TAC[FRACTIONAL_LINEAR_ID] THEN
      ASM_SIMP_TAC[LAURENT_COEFFMAP_QEXPAND] THEN
      MP_TAC(ISPECL
       [`l:num`;
        `laurent_coeffmap (k,complex_ring) (sg:A->complex)
           (laurent_coeffmap (rational_field,k) (h:real->A) f)`;
        `FF:complex->complex`] HASSUM_QPARAM_QEXPAND_CONVERSE) THEN
      ASM_SIMP_TAC[LAURENT_COEFFMAP; LAURENT_COEFF_IN_CARRIER] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
    MAP_EVERY EXPAND_TAC ["R"; "SL"] THEN REWRITE_TAC[NOT_SUC; SUC_SUB1] THEN
    SUBGOAL_THEN
     `fractional_linear
         (ring_matrix_mul integer_ring sl2_s
          (ring_mat2 (&1) (&n') (&0) (&1):mat2))
             w =
      fractional_linear sl2_s (w + Cx(&n'))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[MOEBIUS_SL2Z_MUL; MAT2_S_IN_SL2Z; MODULAR_GROUP_TRANSLATION;
                   FRACTIONAL_LINEAR_TRANSLATION; int_of_num_th];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`l:num`; `n':num`;
      `laurent_coeffmap (k,complex_ring) (sg:A->complex)
         (laurent_coeffmap (rational_field,k) (h:real->A) g)`;
      `\z. (FF:complex->complex)(fractional_linear sl2_s z)`]
     HASSUM_QPARAM_TPOW_TWIST) THEN
    ASM_SIMP_TAC[LAURENT_COEFFMAP; LAURENT_COEFF_IN_CARRIER] THEN
    DISCH_THEN(MP_TAC o SPEC `w:complex`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(ONCE_REWRITE_RULE[IMP_CONJ] FAMILY_SUMS_EQ) THEN
    X_GEN_TAC `m:int` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    SUBGOAL_THEN `ring_pow k (c:A) n' IN group_carrier(unit_group k)`
    ASSUME_TAC THENL
     [REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[FIELD_UNIT; RING_POW] THEN
      ASM_SMT_TAC[FIELD_IMP_INTEGRAL_DOMAIN; INTEGRAL_DOMAIN_POW_EQ_0];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_zpow (unit_group k) (ring_pow k (c:A) n') m IN ring_carrier k`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`unit_group(k:A ring)`; `ring_pow k (c:A) n'`; `m:int`]
        GROUP_ZPOW) THEN
      ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
      MESON_TAC[RING_UNIT_IN_CARRIER];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_pow k (c:A) n'`;
                   `laurent_coeffmap (rational_field,k) (h:real->A) g`]
                  LAURENT_COEFF_QTWIST) THEN
    ASM_SIMP_TAC[RING_POW] THEN ANTS_TAC THENL
     [ASM_SMT_TAC[FIELD_IMP_INTEGRAL_DOMAIN; INTEGRAL_DOMAIN_POW_EQ_0];
      STRIP_TAC] THEN
    ASM_SIMP_TAC[LAURENT_COEFFMAP] THEN
    MP_TAC(ISPECL [`k:A ring`; `complex_ring`; `sg:A->complex`]
                  RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> W(MP_TAC o PART_MATCH (lhand o rand) th o
                             rand o snd)) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[LAURENT_COEFF_IN_CARRIER]; DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[LAURENT_COEFF_IN_CARRIER; COMPLEX_RING_CLAUSES] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    MP_TAC(MATCH_MP GROUP_HOMOMORPHISM_ZPOW
      (MATCH_MP GROUP_HOMOMORPHISM_UNIT_GROUP
        (ASSUME `ring_homomorphism(k:A ring,complex_ring) sg`))) THEN
    DISCH_THEN(MP_TAC o SPECL [`ring_pow k (c:A) n'`; `m:int`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `complex_ring`; `sg:A->complex`]
                  RING_HOMOMORPHISM_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`c:A`; `n':num`]) THEN
    ASM_REWRITE_TAC[COMPLEX_RING_POW] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[GSYM CEXP_N; CEXP_UNIT_GROUP_ZPOW] THEN AP_TERM_TAC THEN
    REWRITE_TAC[complex_div] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  (* S1: j(q) over C sums to E4^3/Delta *)
  SUBGOAL_THEN
   `!w. w IN upper_halfplane
        ==> ((\m:int. laurent_coeff complex_ring m (modular_jq complex_ring) *
                      nome (&1) (Cx(real_of_int m) * w))
             family_sums (eisenstein_e 4 w pow 3 / modular_discriminant w))
                 (:int)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP HASSUM_JQ_QPARAM) THEN
    MATCH_MP_TAC(ONCE_REWRITE_RULE[IMP_CONJ] FAMILY_SUMS_EQ) THEN
    X_GEN_TAC `m:int` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL [`rational_field`; `complex_ring`;
                   `(sg:A->complex) o (h:real->A)`] MODULAR_JQ_COEFFMAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`rational_field`; `complex_ring`;
                   `(sg:A->complex) o (h:real->A)`; `modular_jq rational_field`]
                  LAURENT_COEFFMAP) THEN
    ASM_SIMP_TAC[MODULAR_JQ] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th; o_THM]) THEN
    CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    COND_CASES_TAC THEN REWRITE_TAC[RING_OF_INT; RING_0];
    ALL_TAC] THEN
  (* S2: the conjugates and their images under sg *)
  SUBGOAL_THEN
   `!i. modular_phiconj k l c i IN ring_carrier(laurent_field (k:A ring))`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [ASM_SIMP_TAC[MODULAR_PHICONJ_0; LAURENT_QEXPAND; MODULAR_JQ;
                   MULT_EQ_0];
      ASM_SIMP_TAC[MODULAR_PHICONJ_SUC] THEN
      MP_TAC(ISPECL [`k:A ring`; `ring_pow k (c:A) i`; `modular_jq(k:A ring)`]
                    LAURENT_COEFF_QTWIST) THEN
      ASM_SIMP_TAC[RING_POW; MODULAR_JQ] THEN ANTS_TAC THENL
       [ASM_SMT_TAC[FIELD_IMP_INTEGRAL_DOMAIN; INTEGRAL_DOMAIN_POW_EQ_0];
        SIMP_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_coeffmap (k,complex_ring) (sg:A->complex)
       (modular_jq k) = modular_jq complex_ring`
  ASSUME_TAC THENL [ASM_SIMP_TAC[MODULAR_JQ_COEFFMAP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. (sg:A->complex)(laurent_coeff k m (modular_jq k)) =
        laurent_coeff complex_ring m (modular_jq complex_ring)`
  ASSUME_TAC THENL
   [GEN_TAC THEN UNDISCH_TAC
     `laurent_coeffmap (k,complex_ring) (sg:A->complex)
        (modular_jq k) = modular_jq complex_ring` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[LAURENT_COEFFMAP; MODULAR_JQ];
    ALL_TAC] THEN
  ABBREV_TAC
   `RH = \i. if i =
       0 then (ring_mat2 (&l) (&0) (&0) (&1):mat2) else hecke_matrix l (i - 1)`
       THEN
  SUBGOAL_THEN
   `!i w. w IN upper_halfplane
          ==> ((\m:int. laurent_coeff complex_ring m
                          (laurent_coeffmap (k,complex_ring) (sg:A->complex)
                             (modular_phiconj k l c i)) *
                        nome (&l) (Cx(real_of_int m) * w))
               family_sums (eisenstein_e 4 (fractional_linear (RH i) w) pow 3 /
                            modular_discriminant (fractional_linear (RH i) w)))
                                (:int)`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN STRUCT_CASES_TAC(SPEC `i:num` num_CASES) THENL
     [EXPAND_TAC "RH" THEN REWRITE_TAC[] THEN
      ASM_SIMP_TAC[MODULAR_PHICONJ_0; LAURENT_COEFFMAP_QEXPAND; MODULAR_JQ;
                   MULT_EQ_0] THEN
      MP_TAC(ISPECL [`l:num`; `modular_jq complex_ring`;
                     `\w. eisenstein_e 4 w pow 3 / modular_discriminant w`]
                    HASSUM_QPARAM_HECKE_DIAG_MATRIX_SMUL) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
    EXPAND_TAC "RH" THEN REWRITE_TAC[NOT_SUC; SUC_SUB1] THEN
    MP_TAC(ISPECL [`l:num`; `n':num`; `modular_jq complex_ring`;
                   `\w. eisenstein_e 4 w pow 3 / modular_discriminant w`]
                  HASSUM_QPARAM_HECKE_MATRIX_SMUL) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `w:complex`) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(ONCE_REWRITE_RULE[IMP_CONJ] FAMILY_SUMS_EQ) THEN
    X_GEN_TAC `m:int` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    SUBGOAL_THEN
     `ring_pow k (c:A) n' IN group_carrier(unit_group k)`
    ASSUME_TAC THENL
     [REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[FIELD_UNIT; RING_POW] THEN
      ASM_SMT_TAC[FIELD_IMP_INTEGRAL_DOMAIN; INTEGRAL_DOMAIN_POW_EQ_0];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_zpow (unit_group k) (ring_pow k (c:A) n') m IN ring_carrier k`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`unit_group(k:A ring)`; `ring_pow k (c:A) n'`; `m:int`]
        GROUP_ZPOW) THEN
      ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
      MESON_TAC[RING_UNIT_IN_CARRIER];
      ALL_TAC] THEN
    ASM_SIMP_TAC[MODULAR_PHICONJ_SUC] THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_pow k (c:A) n'`; `modular_jq(k:A ring)`]
                  LAURENT_COEFF_QTWIST) THEN
    ASM_SIMP_TAC[RING_POW] THEN ANTS_TAC THENL
     [ASM_SMT_TAC[FIELD_IMP_INTEGRAL_DOMAIN; INTEGRAL_DOMAIN_POW_EQ_0];
      STRIP_TAC] THEN
    ASM_SIMP_TAC[LAURENT_COEFFMAP] THEN
    MP_TAC(ISPECL [`k:A ring`; `complex_ring`; `sg:A->complex`]
                  RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> W(MP_TAC o PART_MATCH (lhand o rand) th o
                             rand o snd)) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[LAURENT_COEFF_IN_CARRIER]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    MP_TAC(MATCH_MP GROUP_HOMOMORPHISM_ZPOW
      (MATCH_MP GROUP_HOMOMORPHISM_UNIT_GROUP
        (ASSUME `ring_homomorphism(k:A ring,complex_ring) sg`))) THEN
    DISCH_THEN(MP_TAC o SPECL [`ring_pow k (c:A) n'`; `m:int`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `complex_ring`; `sg:A->complex`]
                  RING_HOMOMORPHISM_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`c:A`; `n':num`]) THEN
    ASM_REWRITE_TAC[COMPLEX_RING_POW] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[GSYM CEXP_N; CEXP_UNIT_GROUP_ZPOW] THEN AP_TERM_TAC THEN
    REWRITE_TAC[complex_div] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  (* the conj slots at the coset representatives *)
  SUBGOAL_THEN
   `!i w. w IN upper_halfplane
          ==> eisenstein_e 4
              (fractional_linear (ring_mat2 (&l) (&0) (&0) (&1):mat2)
                          (fractional_linear ((R:num->mat2) i) w)) pow 3 /
              modular_discriminant
                  (fractional_linear (ring_mat2 (&l) (&0) (&0) (&1):mat2)
                   (fractional_linear (R i) w)) =
              eisenstein_e 4 (fractional_linear ((RH:num->mat2) i) w) pow 3 /
              modular_discriminant (fractional_linear (RH i) w)`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
    MAP_EVERY EXPAND_TAC ["R"; "RH"] THEN
    STRUCT_CASES_TAC(SPEC `i:num` num_CASES) THEN
    REWRITE_TAC[NOT_SUC; SUC_SUB1; FRACTIONAL_LINEAR_ID] THEN
    SUBGOAL_THEN
     `fractional_linear
         (ring_matrix_mul integer_ring sl2_s
          (ring_mat2 (&1) (&n') (&0) (&1):mat2))
             w =
      fractional_linear sl2_s (w + Cx(&n'))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[MOEBIUS_SL2Z_MUL; MAT2_S_IN_SL2Z; MODULAR_GROUP_TRANSLATION;
                   FRACTIONAL_LINEAR_TRANSLATION; int_of_num_th];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `fractional_linear (ring_mat2 (&l) (&0) (&0) (&1):mat2)
         (fractional_linear sl2_s (w + Cx(&n'))) =
      fractional_linear sl2_s (fractional_linear (hecke_matrix l n') w)`
    SUBST1_TAC THENL
     [REWRITE_TAC[MOEBIUS_HECKE_DIAG_MATRIX; MOEBIUS_HECKE_MATRIX;
                  FRACTIONAL_LINEAR_S;
                  complex_div; COMPLEX_INV_MUL; COMPLEX_INV_INV] THEN
      CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    MATCH_MP_TAC E4_CUBE_DIV_DISCRIMINANT_SMUL THEN
    ASM_SIMP_TAC[MAT2_S_IN_SL2Z; UHP_MOEBIUS_HECKE_MATRIX];
    ALL_TAC] THEN
  (* the interpolation sum as q-series *)
  MP_TAC(ISPECL
   [`&l:real`; `0..l`;
    `\i:num. laurent_coeffmap (k,complex_ring) (sg:A->complex)
              ((SL:num->((1->num)->A)#((1->num)->A)->bool) i)`;
    `\i:num. laurent_coeffmap (k,complex_ring) (sg:A->complex)
              (modular_phiconj k l c i)`;
    `\i w. (FF:complex->complex)(fractional_linear ((R:num->mat2) i) w)`;
    `\i w. eisenstein_e 4
        (fractional_linear (ring_mat2 (&l) (&0) (&0) (&1):mat2)
                        (fractional_linear ((R:num->mat2) i) w)) pow 3 /
           modular_discriminant
               (fractional_linear (ring_mat2 (&l) (&0) (&0) (&1):mat2)
                (fractional_linear (R i) w))`]
   HASSUM_QPARAM_POLY_COEFF_INTERP) THEN
  REWRITE_TAC[FINITE_NUMSEG] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[REAL_OF_NUM_LT; LE_1];
      REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[LAURENT_COEFFMAP; MODULAR_PHICONJ_IN_CARRIER];
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[]];
    DISCH_THEN(MP_TAC o SPEC `n:num`)] THEN
  MP_TAC(ISPECL
   [`laurent_field (k:A ring)`; `laurent_field complex_ring`;
    `laurent_coeffmap (k,complex_ring) (sg:A->complex)`; `0..l`;
    `SL:num->((1->num)->A)#((1->num)->A)->bool`;
    `modular_phiconj k l (c:A)`; `n:num`] POLY_INTERP_COEFF_HOMOMORPHISM) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_COEFFMAP; FINITE_NUMSEG;
               MODULAR_PHICONJ_IN_CARRIER] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `laurent_coeffmap (k,complex_ring) (sg:A->complex)
      (laurent_coeffmap (rational_field,k) (h:real->A)
        (laurent_qexpand rational_field l e)) =
    laurent_qexpand complex_ring l
      (laurent_coeffmap (k,complex_ring) sg
        (laurent_coeffmap (rational_field,k) h e))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[LAURENT_COEFFMAP_QEXPAND; LAURENT_COEFFMAP];
    ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`l:num`;
    `laurent_coeffmap (k,complex_ring) (sg:A->complex)
       (laurent_coeffmap (rational_field,k) (h:real->A) e)`;
    `\w. coeff n (ring_sum (poly_ring complex_ring (:1)) (0..l)
           (\i. ring_mul (poly_ring complex_ring (:1))
                  (poly_const complex_ring
                    ((FF:complex->complex)(fractional_linear ((R:num->mat2) i)
                        w)))
                  (ring_product (poly_ring complex_ring (:1))
                     ((0..l) DELETE i)
                     (\j. poly_sub complex_ring (poly_var complex_ring one)
                            (poly_const complex_ring
                              (eisenstein_e 4
                               (fractional_linear
                                (ring_mat2 (&l) (&0) (&0) (&1):mat2)
                                           (fractional_linear (R j) w)) pow 3 /
                               modular_discriminant
                                   (fractional_linear
                                    (ring_mat2 (&l) (&0) (&0) (&1):mat2)
                                          (fractional_linear (R j) w))))))))`]
   HASSUM_QPARAM_QEXPAND) THEN
  ASM_SIMP_TAC[LAURENT_COEFFMAP; LAURENT_COEFF_IN_CARRIER] THEN
  DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The product of the differences of the first conjugate of j and the        *)
(* others is nonzero.                                                        *)
(* ------------------------------------------------------------------------- *)

let MODULAR_PHICONJ_DIFF_PRODUCT_NONZERO = prove
 (`!(k:A ring) l c.
        field k /\ prime l /\ c IN ring_carrier k /\ ring_order k c = l
        ==> ~(ring_product (laurent_field k) ((0..l) DELETE 0)
                (\m. ring_sub (laurent_field k) (modular_phiconj k l c 0)
                                (modular_phiconj k l c m)) =
              ring_0 (laurent_field k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~((l:num) = 0)` ASSUME_TAC THENL
  [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `~(c:A = ring_0 k)` ASSUME_TAC THENL
  [DISCH_TAC THEN UNDISCH_TAC `ring_order k (c:A) = l` THEN
   ASM_SIMP_TAC[RING_ORDER_0; FIELD_IMP_NONTRIVIAL_RING]; ALL_TAC] THEN
  SUBGOAL_THEN `integral_domain(laurent_field(k:A ring))` ASSUME_TAC THENL
  [ASM_MESON_TAC[LAURENT_FIELD; FIELD_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
  SIMP_TAC[INTEGRAL_DOMAIN_PRODUCT_EQ_0; FINITE_DELETE; FINITE_NUMSEG;
           ASSUME `integral_domain(laurent_field(k:A ring))`] THEN
  REWRITE_TAC[NOT_EXISTS_THM; IN_DELETE; IN_NUMSEG; LE_0] THEN
  X_GEN_TAC `m:num` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`laurent_field(k:A ring)`; `modular_phiconj k l (c:A) 0`;
                 `modular_phiconj k l (c:A) m`] RING_SUB_EQ_0) THEN
  ASM_SIMP_TAC[MODULAR_PHICONJ_IN_CARRIER] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:num`; `c:A`; `0`; `m:num`]
    MODULAR_PHICONJ_INJECTIVE) THEN
  ASM_REWRITE_TAC[LE_0] THEN ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* If every coefficient of the interpolation sum descends to Q[jq], then     *)
(* the image of f times the difference product is the image of an            *)
(* element of the function field of X0(l).                                   *)
(* ------------------------------------------------------------------------- *)

let X0_FUNCTION_FIELD_MUL_DHAT_OF_DATA = prove
 (`!(k:A ring) (h:real->A) l c f g.
        field k /\ ring_homomorphism(rational_field,k) h /\ prime l /\
        c IN ring_carrier k /\ ring_order k c = l /\
        f IN ring_carrier(laurent_field rational_field) /\
        g IN ring_carrier(laurent_field rational_field) /\
        (!n. ?e. e IN ring_carrier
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
                   (laurent_qexpand rational_field l e))
        ==> ?x. x IN ring_carrier(x0_function_field rational_field l) /\
                laurent_coeffmap (rational_field,k) h
                  (laurent_qexpand rational_field l x) =
                ring_mul (laurent_field k)
                  (laurent_coeffmap (rational_field,k) h
                     (laurent_qexpand rational_field l f))
                  (ring_product (laurent_field k) ((0..l) DELETE 0)
                     (\m. ring_sub (laurent_field k) (modular_phiconj k l c 0)
                                     (modular_phiconj k l c m)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[SKOLEM_THM]) THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num->((1->num)->real)#((1->num)->real)->bool`
    (LABEL_TAC "e")) THEN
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
  EXISTS_TAC
   `ring_sum (laurent_field rational_field)
      (0..poly_deg (laurent_field (k:A ring))
            (P:(1->num)->((1->num)->A)#((1->num)->A)->bool))
      (\n. ring_mul (laurent_field rational_field)
             ((e:num->((1->num)->real)#((1->num)->real)->bool) n)
             (ring_pow (laurent_field rational_field)
                (laurent_qexpand rational_field l (modular_jq rational_field))
                n))` THEN
  CONJ_TAC THENL
  [MATCH_MP_TAC IN_SUBFIELD_SUM THEN
   ASM_SIMP_TAC[IN_SUBFIELD_MUL; IN_SUBFIELD_POW];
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
  [MP_TAC(ISPECL [`laurent_field(k:A ring)`; `modular_phiconj k l (c:A) 0`;
                  `P:(1->num)->((1->num)->A)#((1->num)->A)->bool`]
     POLY_EVAL_EXPAND) THEN
   ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MODULAR_PHICONJ_IN_CARRIER THEN
    ASM_REWRITE_TAC[];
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

(* ------------------------------------------------------------------------- *)
(* Membership of f in the function field of X0(l) from the data of a         *)
(* field k with a primitive l-th root of unity c, whose fixed elements       *)
(* are rational, and an embedding of k into the complex numbers.             *)
(* ------------------------------------------------------------------------- *)

let MEM_X0_FUNCTION_FIELD_OF_DATA = prove
 (`!(k:A ring) (h:real->A) (sg:A->complex) l c f g (FF:complex->complex).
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
        ==> f IN ring_carrier(x0_function_field rational_field l)`,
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
   `!f1 g1 (FF1:complex->complex).
        f1 IN ring_carrier(laurent_field rational_field) /\
        g1 IN ring_carrier(laurent_field rational_field) /\
        (!z. z IN upper_halfplane
             ==> ((\m:int. Cx(laurent_coeff rational_field m f1) *
                           nome (&1) (Cx(real_of_int m) * z))
                  family_sums (FF1 z)) (:int)) /\
        (!z. z IN upper_halfplane
             ==> ((\m:int. Cx(laurent_coeff rational_field m g1) *
                           nome (&l) (Cx(real_of_int m) * z))
                  family_sums (FF1(fractional_linear sl2_s z))) (:int)) /\
        (!A z. A IN congruence_subgroup_0 l /\ z IN upper_halfplane
         ==> FF1(fractional_linear A z) = FF1 z)
        ==> ?x. x IN ring_carrier(x0_function_field rational_field l) /\
                laurent_coeffmap (rational_field,k) (h:real->A)
                  (laurent_qexpand rational_field l x) =
                ring_mul (laurent_field k)
                  (laurent_coeffmap (rational_field,k) h
                     (laurent_qexpand rational_field l f1))
                  (ring_product (laurent_field k) ((0..l) DELETE 0)
                  (\m. ring_sub (laurent_field k) (modular_phiconj k l c 0)
                                  (modular_phiconj k l (c:A) m)))`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC X0_FUNCTION_FIELD_MUL_DHAT_OF_DATA THEN
    EXISTS_TAC `g1:((1->num)->real)#((1->num)->real)->bool` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `n:num` THEN
    MP_TAC(ISPECL
     [`k:A ring`; `h:real->A`; `l:num`; `c:A`;
      `f1:((1->num)->real)#((1->num)->real)->bool`;
      `g1:((1->num)->real)#((1->num)->real)->bool`; `n:num`]
     LAURENT_QSLOTS_INTERP_COEFF_DESCENDS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:((1->num)->real)#((1->num)->real)->bool`
      STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `e:((1->num)->real)#((1->num)->real)->bool` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MEM_ADJOIN_JQ_OF_HASSUM_OF_SLASH_INVARIANT THEN
    EXISTS_TAC
     `\w. coeff n (ring_sum (poly_ring complex_ring (:1)) (0..l)
            (\i. ring_mul (poly_ring complex_ring (:1))
                   (poly_const complex_ring
                     (FF1(fractional_linear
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
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
      MATCH_MP_TAC MODULAR_QSLOTS_HASSUM_COSETINTERP_COEFF THEN
      MAP_EVERY EXISTS_TAC
       [`k:A ring`; `h:real->A`; `sg:A->complex`; `c:A`;
        `f1:((1->num)->real)#((1->num)->real)->bool`;
        `g1:((1->num)->real)#((1->num)->real)->bool`] THEN
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL
       [`l:num`; `FF1:complex->complex`;
        `\w. eisenstein_e 4
            (fractional_linear (ring_mat2 (&l) (&0) (&0) (&1):mat2) w)
            pow 3 /
             modular_discriminant
                 (fractional_linear (ring_mat2 (&l) (&0) (&0) (&1):mat2) w)`;
        `A:mat2`; `z:complex`; `n:num`]
       MODULAR_COSETINTERP_COEFF_SL2Z_INVARIANT) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL
   [`f:((1->num)->real)#((1->num)->real)->bool`;
    `g:((1->num)->real)#((1->num)->real)->bool`; `FF:complex->complex`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:((1->num)->real)#((1->num)->real)->bool`
    STRIP_ASSUME_TAC) THEN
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
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`ring_1 (laurent_field rational_field)`;
    `ring_1 (laurent_field rational_field)`; `\w:complex. Cx(&1)`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_1]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:((1->num)->real)#((1->num)->real)->bool`
    STRIP_ASSUME_TAC) THEN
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
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
  [EXPAND_TAC "io" THEN REWRITE_TAC[o_THM]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> RULE_ASSUM_TAC(REWRITE_RULE
   [MATCH_MP RING_HOMOMORPHISM_1 th])) THEN
  ABBREV_TAC `D = (ring_product (laurent_field k) ((0..l) DELETE 0)
                  (\m. ring_sub (laurent_field k) (modular_phiconj k l c 0)
                                  (modular_phiconj k l (c:A) m)))` THEN
  SUBGOAL_THEN `D IN ring_carrier(laurent_field (k:A ring))` ASSUME_TAC THENL
  [EXPAND_TAC "D" THEN REWRITE_TAC[RING_PRODUCT]; ALL_TAC] THEN
  SUBGOAL_THEN `~(D = ring_0(laurent_field (k:A ring)))` ASSUME_TAC THENL
  [EXPAND_TAC "D" THEN MATCH_MP_TAC MODULAR_PHICONJ_DIFF_PRODUCT_NONZERO THEN
   ASM_REWRITE_TAC[];
   ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[RING_MUL_LID]) THEN
  ABBREV_TAC `X = ring_carrier(x0_function_field rational_field l)` THEN
  SUBGOAL_THEN `X subfield_of laurent_field rational_field` ASSUME_TAC THENL
  [EXPAND_TAC "X" THEN REWRITE_TAC[x0_function_field] THEN
   MATCH_MP_TAC SUBFIELD_SUBFIELD_GENERATED THEN ASM_SIMP_TAC[LAURENT_FIELD];
   ALL_TAC] THEN
  SUBGOAL_THEN
   `x IN ring_carrier(laurent_field rational_field) /\
    d IN ring_carrier(laurent_field rational_field)`
  STRIP_ASSUME_TAC THENL
  [ASM_SMT_TAC[subfield_of; subring_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(io:(((1->num)->real)#((1->num)->real)->bool)->
        (((1->num)->A)#((1->num)->A)->bool)) d = D`
  ASSUME_TAC THENL [ASM_SMT_TAC[RING_MUL_LID]; ALL_TAC] THEN
  SUBGOAL_THEN `~(d = ring_0(laurent_field rational_field))` ASSUME_TAC THENL
  [DISCH_TAC THEN UNDISCH_TAC `~(D = ring_0(laurent_field (k:A ring)))` THEN
   REWRITE_TAC[] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_0];
   ALL_TAC] THEN
  MATCH_MP_TAC IN_SUBFIELD_MUL_CANCEL THEN
  MAP_EVERY EXISTS_TAC [`laurent_field rational_field`;
                        `d:((1->num)->real)#((1->num)->real)->bool`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_mul (laurent_field rational_field) f d = x`
   (fun th -> ASM_REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL [`laurent_field rational_field`; `laurent_field(k:A ring)`;
                 `io:(((1->num)->real)#((1->num)->real)->bool)->
                     (((1->num)->A)#((1->num)->A)->bool)`]
    FIELD_RING_HOMOMORPHISM_MONOMORPHISM) THEN
  ASM_SIMP_TAC[LAURENT_FIELD; FIELD_IMP_NONTRIVIAL_RING; ring_monomorphism] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_MUL] THEN
  ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL (ASSUME
   `ring_homomorphism(laurent_field rational_field,laurent_field k)
      (io:(((1->num)->real)#((1->num)->real)->bool)->
          (((1->num)->A)#((1->num)->A)->bool))`);
               RING_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* If F is Gamma0(l)-invariant on the upper half plane for a prime l,        *)
(* with q-expansions f at the cusp infinity and g (in q^(1/l)) at the        *)
(* cusp 0, then f lies in the function field of X0(l).                       *)
(* ------------------------------------------------------------------------- *)

let MEM_MODULAR_FUNCTION_FIELD_OF_HASSUM_OF_GAMMA0_INVARIANT = prove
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
         ==> FF(fractional_linear A z) = FF z)
        ==> f IN ring_carrier(x0_function_field rational_field l)`,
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
    `FF:complex->complex`] MEM_X0_FUNCTION_FIELD_OF_DATA) THEN
  ASM_SIMP_TAC[I_THM; RING_HOMOMORPHISM_RATIONAL_SUBFIELD_GENERATED_CX;
               RING_HOMOMORPHISM_SUBFIELD_INCLUSION;
               NUMBER_FIELD_IMP_FIELD] THEN
  X_GEN_TAC `x:complex` THEN STRIP_TAC THEN
  MATCH_MP_TAC CYCLOTOMIC_SUBFIELD_FIXED_RATIONAL THEN
  EXISTS_TAC `l:num` THEN ASM_REWRITE_TAC[]);;

the_interface := modcurve_jqfield_saved_interface;;
