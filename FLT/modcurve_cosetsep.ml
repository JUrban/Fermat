(* ========================================================================== *)
(* Separability of the coset polynomial and its characterization by roots:   *)
(* over a field k with c of order N and a Laurent series f with a simple     *)
(* pole q^-1, the product of X minus the coset conjugates of f is separable, *)
(* and it is the only monic polynomial of its degree vanishing at all of     *)
(* them; with a general lemma: a product of distinct linear factors over a   *)
(* field is separable. No new constants.                                     *)
(* ========================================================================== *)

let modcurve_cosetsep_saved_interface = !the_interface;;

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
needs "FLT/modcurve_primcoset.ml";;

prioritize_real();;

(* -------------------------------------------------------------------------- *)
(* POLY_SEPARABLE_RING_PRODUCT_X_MINUS: general: over a field k the product   *)
(* of the linear polynomials X - a i over a finite index set s on which a is  *)
(* injective (with values in k) is separable (a non-separable polynomial has  *)
(* fewer roots than its degree, POLY_INSEPARABLE_ROOTS_LT_DEG, while the a i  *)
(* are CARD s distinct roots).                                                *)
(* -------------------------------------------------------------------------- *)
let POLY_SEPARABLE_RING_PRODUCT_X_MINUS = prove
 (`!(k:A ring) (a:K->A) s.
     field k /\ FINITE s /\ (!i. i IN s ==> a i IN ring_carrier k) /\
     (!i j. i IN s /\ j IN s /\ a i = a j ==> i = j)
     ==> poly_separable k
           (ring_product (poly_ring k (:1)) s
              (\i. poly_sub k (poly_var k one) (poly_const k (a i))))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `p = ring_product (poly_ring k (:1)) s
          (\i. poly_sub k (poly_var k one) (poly_const k ((a:K->A) i)))` THEN
  SUBGOAL_THEN
   `monic (k:A ring) (p:(1->num)->A) /\ p IN ring_carrier(poly_ring k (:1))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "p" THEN REWRITE_TAC[RING_PRODUCT] THEN
    MATCH_MP_TAC MONIC_POLY_PRODUCT THEN
    ASM_SIMP_TAC[MONIC_X_MINUS_A; RING_POLYNOMIAL_X_MINUS_A];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((p:(1->num)->A) = poly_0 (k:A ring))` ASSUME_TAC THENL
   [MATCH_MP_TAC MONIC_IMP_NONZERO THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [ASM_MESON_TAC[POLY_RING_CLAUSES; IN_ELIM_THM];
      ASM_MESON_TAC[FIELD_IMP_NONTRIVIAL_RING]];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`I:A->A`; `k:A ring`; `k:A ring`; `p:(1->num)->A`]
    POLY_INSEPARABLE_ROOTS_LT_DEG) THEN
  MP_TAC(ISPECL [`I:A->A`; `k:A ring`; `k:A ring`; `p:(1->num)->A`]
    POLY_ROOT_BOUND_EXTENSION) THEN
  ASM_REWRITE_TAC[FIELD_EXTENSION_REFL; I_O_ID] THEN
  STRIP_TAC THEN REWRITE_TAC[NOT_LT] THEN
  TRANS_TAC LE_TRANS `CARD(s:K->bool)` THEN CONJ_TAC THENL
   [EXPAND_TAC "p" THEN MATCH_MP_TAC POLY_DEG_RING_PRODUCT_X_MINUS_LE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `CARD(s:K->bool) = CARD(IMAGE (a:K->A) s)` SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC CARD_IMAGE_INJ THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC CARD_SUBSET THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `i:K` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (is_var o rhs o concl)) THEN
  W(MP_TAC o PART_MATCH (lhand o rand) POLY_EVAL_RING_PRODUCT o lhand o snd)
      THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[POLY_RING_CLAUSES; IN_ELIM_THM; RING_POLYNOMIAL_X_MINUS_A;
                  SUBSET_UNIV];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_PRODUCT_ZERO THEN EXISTS_TAC `i:K` THEN
  ASM_SIMP_TAC[POLY_EVAL_SUB; POLY_EVAL_VAR; POLY_EVAL_CONST;
               RING_POLYNOMIAL_VAR; RING_POLYNOMIAL_CONST; RING_SUB_REFL]);;

(* -------------------------------------------------------------------------- *)
(* LAURENT_COSETCONJ_INJ: helper: for c of order N (nonzero) in a field k and *)
(* a Laurent series f with a nonzero coefficient at q^-1 and none below, the  *)
(* coset conjugates laurent_cosetconj k c f t are pairwise distinct for t in  *)
(* modular_primcosetreps N: the lowest coefficient of the conjugate for       *)
(* (a,b,d) sits at q^-(a a) and is the inverse of c^(a b) times the q^-1      *)
(* coefficient of f, which determines a, then d = N / a, then b < d.          *)
(* -------------------------------------------------------------------------- *)
let LAURENT_COSETCONJ_INJ =
  let COSETSUBST_COEFF_LOW = prove
   (`!(k:A ring) c f a b.
       field k /\ c IN ring_carrier k /\ ~(c = ring_0 k) /\ ~(a = 0) /\
       f IN ring_carrier(laurent_field k) /\
       (!m. m < -- &1 ==> laurent_coeff k m f = ring_0 k)
       ==> (!i. i < --(&(a * a))
                ==> laurent_coeff k i (laurent_cosetsubst k c a b f) =
                    ring_0 k) /\
           laurent_coeff k (--(&(a * a))) (laurent_cosetsubst k c a b f) =
           ring_mul k (group_inv (unit_group k) (ring_pow k c (a * b)))
                      (laurent_coeff k (-- &1) f)`,
    (REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `c:A`; `a:num`; `b:num`;
        `f:((1->num)->A)#((1->num)->A)->bool`]
      LAURENT_COEFF_COSETSUBST) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&0 < &(a * a):int` ASSUME_TAC THENL
     [REWRITE_TAC[INT_OF_NUM_LT; LT_NZ; MULT_EQ_0] THEN ASM_REWRITE_TAC[];
      ALL_TAC]) THEN
    (SUBGOAL_THEN
     `ring_pow k c (a * b) IN group_carrier(unit_group (k:A ring))`
    ASSUME_TAC THENL
     [REWRITE_TAC[CONJUNCT1 UNIT_GROUP; IN_ELIM_THM] THEN
      MATCH_MP_TAC RING_UNIT_POW THEN ASM_SIMP_TAC[FIELD_UNIT];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [ALL_TAC;
      REWRITE_TAC[INT_DIVIDES_RNEG; INT_DIVIDES_REFL] THEN
      SUBGOAL_THEN `--(&(a * a)) div &(a * a) = -- &1` SUBST1_TAC THENL
       [REWRITE_TAC[INT_ARITH `--(&(a * a):int) = -- &1 * &(a * a)`] THEN
        MATCH_MP_TAC(CONJUNCT1 INT_DIV_MUL) THEN
        ASM_SIMP_TAC[INT_LT_IMP_NE];
        ASM_SIMP_TAC[GROUP_ZPOW_MINUS1]]]) THEN
    (X_GEN_TAC `i:int` THEN DISCH_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[]
        THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `q:int` SUBST_ALL_TAC o
      REWRITE_RULE[int_divides]) THEN
    ASM_SIMP_TAC[CONJUNCT2 INT_DIV_MUL; INT_LT_IMP_NE] THEN
    SUBGOAL_THEN `q < -- &1:int` ASSUME_TAC THENL
     [SUBGOAL_THEN `&(a * a) * q < &(a * a) * -- &1:int` MP_TAC THENL
       [ASM_REWRITE_TAC[INT_MUL_RNEG; INT_MUL_RID];
        ASM_SIMP_TAC[INT_LT_LMUL_EQ]];
      ASM_SIMP_TAC[]] THEN
    MATCH_MP_TAC RING_MUL_RZERO THEN
    MP_TAC(ISPECL [`unit_group(k:A ring)`; `ring_pow k c (a * b):A`; `q:int`]
      GROUP_ZPOW) THEN
    ASM_REWRITE_TAC[CONJUNCT1 UNIT_GROUP; IN_ELIM_THM] THEN
    MESON_TAC[ring_unit])) in
  prove
 (`!(k:A ring) N c f t t'.
     field k /\ ~(N = 0) /\ c IN ring_carrier k /\ ring_order k c = N /\
     f IN ring_carrier(laurent_field k) /\
     ~(laurent_coeff k (-- &1) f = ring_0 k) /\
     (!m. m < -- &1 ==> laurent_coeff k m f = ring_0 k) /\
     t IN modular_primcosetreps N /\ t' IN modular_primcosetreps N /\
     laurent_cosetconj k c f t = laurent_cosetconj k c f t'
     ==> t = t'`,
  (GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:num`; `b:num`; `d:num`; `a':num`; `b':num`;
                       `d':num`] THEN
  STRIP_TAC THEN
  UNDISCH_TAC `(a:num,b:num,d:num) IN modular_primcosetreps N` THEN
  UNDISCH_TAC `(a':num,b':num,d':num) IN modular_primcosetreps N` THEN
  ASM_SIMP_TAC[IN_MODULAR_PRIMCOSETREPS] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(a = 0) /\ ~(a' = 0)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[MULT_CLAUSES]; ALL_TAC] THEN
  SUBGOAL_THEN `~(c = ring_0 (k:A ring))` ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `c:A`; `N:num`] RING_ORDER_EQ_LEAST) THEN
    ASM_REWRITE_TAC[RING_POW_ZERO] THEN ASM_MESON_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  UNDISCH_TAC `laurent_cosetconj (k:A ring) c f (a,b,d) =
               laurent_cosetconj k c f (a',b',d')` THEN
  ASM_SIMP_TAC[LAURENT_COSETCONJ_TRIPLE] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A`; `f:((1->num)->A)#((1->num)->A)->bool`;
                 `a:num`; `b:num`] COSETSUBST_COEFF_LOW) THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A`; `f:((1->num)->A)#((1->num)->A)->bool`;
                 `a':num`; `b':num`] COSETSUBST_COEFF_LOW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC) THEN
  (SUBGOAL_THEN `!x. ring_pow k c x IN group_carrier(unit_group (k:A ring))`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[CONJUNCT1 UNIT_GROUP; IN_ELIM_THM] THEN
    MATCH_MP_TAC RING_UNIT_POW THEN ASM_SIMP_TAC[FIELD_UNIT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. group_inv (unit_group k) (ring_pow k c x) IN ring_carrier k /\
        ~(group_inv (unit_group k) (ring_pow k c x) = ring_0 (k:A ring))`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`unit_group(k:A ring)`; `ring_pow k c x:A`] GROUP_INV) THEN
    ASM_REWRITE_TAC[CONJUNCT1 UNIT_GROUP; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[FIELD_UNIT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. ~(ring_mul k (group_inv (unit_group k) (ring_pow k c x))
                    (laurent_coeff k (-- &1) f) = ring_0 (k:A ring))`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                 LAURENT_COEFF_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `(a:num) * a = a' * a'` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM LE_ANTISYM; GSYM NOT_LT] THEN CONJ_TAC THEN
    DISCH_TAC THENL
     [UNDISCH_TAC
       `!i. i < --(&(a' * a'))
            ==> laurent_coeff k i (laurent_cosetsubst k c a' b' f) =
                ring_0 (k:A ring)` THEN
      DISCH_THEN(MP_TAC o SPEC `--(&(a * a)):int`) THEN
      ASM_REWRITE_TAC[INT_LT_NEG2; INT_OF_NUM_LT];
      UNDISCH_TAC
       `!i. i < --(&(a * a))
            ==> laurent_coeff k i (laurent_cosetsubst k c a' b' f) =
                ring_0 (k:A ring)` THEN
      DISCH_THEN(MP_TAC o SPEC `--(&(a' * a')):int`) THEN
      ASM_REWRITE_TAC[INT_LT_NEG2; INT_OF_NUM_LT]];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `a':num = a` SUBST_ALL_TAC THENL
   [UNDISCH_TAC `(a:num) * a = a' * a'` THEN
    REWRITE_TAC[GSYM EXP_2; EXP_MONO_EQ; ARITH_EQ] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `d':num = d` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[EQ_MULT_LCANCEL]; ALL_TAC] THEN
  REWRITE_TAC[PAIR_EQ] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o
    check (fun th -> concl th = `(a:num) * d = N`)) THEN
  SUBGOAL_THEN
   `group_inv (unit_group k) (ring_pow k c (a * b)) =
    group_inv (unit_group k) (ring_pow k c (a * b')):A`
  MP_TAC THENL
   [MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_RCANCEL THEN EXISTS_TAC `k:A ring` THEN
    EXISTS_TAC
     `laurent_coeff k (-- &1) (f:((1->num)->A)#((1->num)->A)->bool)` THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; LAURENT_COEFF_IN_CARRIER] THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_eq(concl th) &&
      fst(strip_comb(lhs(concl th))) =
      `laurent_coeff:(A)ring->int->(((1->num)->A)#((1->num)->A)->bool)->A`))
    THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[GROUP_INV_EQ] THEN DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A`; `a * b:num`; `a * b':num`]
    RING_POW_EQ_LT_EQ) THEN
  ASM_REWRITE_TAC[LT_MULT_LCANCEL; EQ_MULT_LCANCEL]));;

(* -------------------------------------------------------------------------- *)
(* LAURENT_COSETPOLY_SEPARABLE: under the same hypotheses the coset           *)
(* polynomial laurent_cosetpoly k c N f (the product of X minus the coset    *)
(* conjugates) is separable over the Laurent series field.                   *)
(* -------------------------------------------------------------------------- *)
let LAURENT_COSETPOLY_SEPARABLE = prove
 (`!(k:A ring) N c f.
     field k /\ ~(N = 0) /\ c IN ring_carrier k /\ ring_order k c = N /\
     f IN ring_carrier(laurent_field k) /\
     ~(laurent_coeff k (-- &1) f = ring_0 k) /\
     (!m. m < -- &1 ==> laurent_coeff k m f = ring_0 k)
     ==> poly_separable (laurent_field k) (laurent_cosetpoly k c N f)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!t. t IN modular_primcosetreps N
        ==> laurent_cosetconj k c f t IN ring_carrier(laurent_field (k:A ring))`
  ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`a:num`; `b:num`; `d:num`] THEN
    ASM_SIMP_TAC[IN_MODULAR_PRIMCOSETREPS] THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(a = 0)` ASSUME_TAC THENL
     [ASM_MESON_TAC[MULT_CLAUSES]; ALL_TAC] THEN
    SUBGOAL_THEN `~(c = ring_0 (k:A ring))` ASSUME_TAC THENL
     [DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `c:A`; `N:num`] RING_ORDER_EQ_LEAST) THEN
      ASM_REWRITE_TAC[RING_POW_ZERO] THEN ASM_MESON_TAC[FIELD_NONTRIVIAL];
      ALL_TAC] THEN
    ASM_SIMP_TAC[LAURENT_COSETCONJ_TRIPLE; LAURENT_COEFF_COSETSUBST];
    ALL_TAC] THEN
  REWRITE_TAC[LAURENT_COSETPOLY] THEN
  MATCH_MP_TAC POLY_SEPARABLE_RING_PRODUCT_X_MINUS THEN
  ASM_SIMP_TAC[LAURENT_FIELD; FINITE_MODULAR_PRIMCOSETREPS] THEN
  MAP_EVERY X_GEN_TAC [`t:num#num#num`; `t':num#num#num`] THEN STRIP_TAC THEN
  MATCH_MP_TAC LAURENT_COSETCONJ_INJ THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `N:num`; `c:A`;
    `f:((1->num)->A)#((1->num)->A)->bool`] THEN
  ASM_REWRITE_TAC[]);;

(* -------------------------------------------------------------------------- *)
(* LAURENT_COSETPOLY_EQ_OF_ROOTS: a monic polynomial p over the Laurent       *)
(* series field of degree CARD(modular_primcosetreps N) that vanishes at      *)
(* every coset conjugate is the coset polynomial (MONIC_POLY_EQ_ROOTS_PRODUCT *)
(* with LAURENT_COSETCONJ_INJ).                                               *)
(* -------------------------------------------------------------------------- *)
let LAURENT_COSETPOLY_EQ_OF_ROOTS = prove
 (`!(k:A ring) N c f p.
     field k /\ ~(N = 0) /\ c IN ring_carrier k /\ ring_order k c = N /\
     f IN ring_carrier(laurent_field k) /\
     ~(laurent_coeff k (-- &1) f = ring_0 k) /\
     (!m. m < -- &1 ==> laurent_coeff k m f = ring_0 k) /\
     p IN ring_carrier(poly_ring (laurent_field k) (:1)) /\
     monic (laurent_field k) p /\
     poly_deg (laurent_field k) p = CARD(modular_primcosetreps N) /\
     (!t. t IN modular_primcosetreps N
          ==> poly_eval (laurent_field k) p (laurent_cosetconj k c f t) =
              ring_0 (laurent_field k))
     ==> p = laurent_cosetpoly k c N f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!t. t IN modular_primcosetreps N
        ==> laurent_cosetconj k c f t IN ring_carrier(laurent_field (k:A ring))`
  ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`a:num`; `b:num`; `d:num`] THEN
    ASM_SIMP_TAC[IN_MODULAR_PRIMCOSETREPS] THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(a = 0)` ASSUME_TAC THENL
     [ASM_MESON_TAC[MULT_CLAUSES]; ALL_TAC] THEN
    SUBGOAL_THEN `~(c = ring_0 (k:A ring))` ASSUME_TAC THENL
     [DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `c:A`; `N:num`] RING_ORDER_EQ_LEAST) THEN
      ASM_REWRITE_TAC[RING_POW_ZERO] THEN ASM_MESON_TAC[FIELD_NONTRIVIAL];
      ALL_TAC] THEN
    ASM_SIMP_TAC[LAURENT_COSETCONJ_TRIPLE; LAURENT_COEFF_COSETSUBST];
    ALL_TAC] THEN
  REWRITE_TAC[LAURENT_COSETPOLY] THEN
  MATCH_MP_TAC MONIC_POLY_EQ_ROOTS_PRODUCT THEN
  ASM_SIMP_TAC[LAURENT_FIELD; FIELD_IMP_INTEGRAL_DOMAIN;
               FINITE_MODULAR_PRIMCOSETREPS] THEN
  MAP_EVERY X_GEN_TAC [`t:num#num#num`; `t':num#num#num`] THEN STRIP_TAC THEN
  MATCH_MP_TAC LAURENT_COSETCONJ_INJ THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `N:num`; `c:A`;
    `f:((1->num)->A)#((1->num)->A)->bool`] THEN
  ASM_REWRITE_TAC[]);;

the_interface := modcurve_cosetsep_saved_interface;;
