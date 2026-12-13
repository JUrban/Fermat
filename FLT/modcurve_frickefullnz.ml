(* -------------------------------------------------------------------------- *)
(* Fricke automorphisms of the full modular function field of every nonzero   *)
(* level N, with the coset-root and q-expansion lemmas they use. Main        *)
(* statement: EXISTS_FRICKE_AUT_FULL_NONZERO.                                *)
(* -------------------------------------------------------------------------- *)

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
needs "Multivariate/lpspaces.ml";;
needs "100/fourier.ml";;
needs "100/sqrt.ml";;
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
needs "100/perfect.ml";;
needs "FLT/modcurve_cosetsep.ml";;
needs "FLT/modcurve_cosetconjc.ml";;
needs "FLT/modcurve_phiroot.ml";;
needs "FLT/modcurve_phigenirred.ml";;

let modcurve_frickefullnz_saved_interface = !the_interface;;
prioritize_num();;

(* For N nonzero there are dedekind_psi N primitive coset representatives
   of level N. *)
let CARD_MODULAR_PRIMCOSETREPS = prove
 (`!N. ~(N = 0) ==> CARD(modular_primcosetreps N) = dedekind_psi N`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM CARD_HNF_PRIM_DEDEKIND_PSI] THEN
  SUBGOAL_THEN
   `hnf_prim N =
    IMAGE (\(a,b,d). (ring_mat2 (&a:int) (&b:int) (&0:int) (&d:int):mat2))
          (modular_primcosetreps N)`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; EXISTS_PAIR_THM] THEN
    CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
    X_GEN_TAC `M:mat2` THEN EQ_TAC THENL
     [REWRITE_TAC[hnf_prim; IN_ELIM_THM; IN_HECKE_MATRICES] THEN
      DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
      REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC [`a:num`; `b:num`; `d:num`] THEN STRIP_TAC THEN
      MAP_EVERY EXISTS_TAC [`a:num`; `b:num`; `d:num`] THEN
      ASM_SIMP_TAC[IN_MODULAR_PRIMCOSETREPS] THEN
      UNDISCH_TAC `mat2_primitive M` THEN
      ASM_REWRITE_TAC[mat2_primitive; RING_MAT2_COMPONENT] THEN
      DISCH_THEN(MP_TAC o SPEC `gcd(&a:int,gcd(&b:int,&d:int))`) THEN
      ANTS_TAC THENL [CONV_TAC INTEGER_RULE; ALL_TAC] THEN
      REWRITE_TAC[GSYM NUM_GCD; GSYM num_divides; DIVIDES_ONE];
      REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC [`a:num`; `b:num`; `d:num`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN
      ASM_SIMP_TAC[MODULAR_PRIMCOSETREPS_HNF_PRIM]];
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC CARD_IMAGE_INJ THEN
    REWRITE_TAC[FINITE_MODULAR_PRIMCOSETREPS; FORALL_PAIR_THM] THEN
    CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
    MAP_EVERY X_GEN_TAC
     [`a:num`; `b:num`; `d:num`; `a':num`; `b':num`; `d':num`] THEN
    DISCH_THEN(MP_TAC o AP_TERM
     `\M:mat2. (M$1$1, M$1$2, M$2$2)` o last o CONJUNCTS) THEN
    REWRITE_TAC[RING_MAT2_COMPONENT; PAIR_EQ; INT_OF_NUM_EQ]]);;

(* The coset substitution with data (c,a,b) of a Laurent series with no
   terms below q^-1 has no terms below q^-(a*a), and its q^-(a*a)
   coefficient is (c^(a*b))^-1 times the q^-1 coefficient (promoted copy of
   the local lemma COSETSUBST_COEFF_LOW of LAURENT_COSETCONJ_INJ in
   FLT/modcurve_cosetsep.ml). *)
let LAURENT_COSETSUBST_COEFF_LOW = prove
 (`!(k:A ring) c f a b.
     field k /\ c IN ring_carrier k /\ ~(c = ring_0 k) /\ ~(a = 0) /\
     f IN ring_carrier(laurent_field k) /\
     (!m:int. m < -- &1 ==> laurent_coeff k m f = ring_0 k)
     ==> (!i:int. i < --(&(a * a))
              ==> laurent_coeff k i (laurent_cosetsubst k c a b f) =
                  ring_0 k) /\
         laurent_coeff k (--(&(a * a)):int) (laurent_cosetsubst k c a b f) =
         ring_mul k (group_inv (unit_group k) (ring_pow k c (a * b)))
                    (laurent_coeff k (-- &1:int) f)`,
  (REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A`; `a:num`; `b:num`;
      `f:((1->num)->A)#((1->num)->A)->bool`]
    LAURENT_COEFF_COSETSUBST) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 < &(a * a):int` ASSUME_TAC THENL
   [REWRITE_TAC[INT_OF_NUM_LT; LT_NZ; MULT_EQ_0] THEN ASM_REWRITE_TAC[];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `ring_pow k c ((a:num) * b) IN group_carrier(unit_group (k:A ring))`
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
  MESON_TAC[ring_unit]));;

(* Modular polynomial data of level N whose coset conjugates of j are all
   roots: every root y of the data at g(j(q^N)), for an injective ring
   endomorphism g of the Laurent field, is g of a coset conjugate of j. *)
let MODULAR_POLYNOMIAL_DATA_ROOT_COSETCONJ = prove
 (`!(k:A ring) N (c:num->num->int) m z g y.
     field k /\ ~(N = 0) /\
     (!a b. m < a \/ m < b ==> c a b = &0) /\
     (!b. c (dedekind_psi N) b = if b = 0 then &1 else &0) /\
     (!a b. dedekind_psi N < a ==> c a b = &0) /\
     z IN ring_carrier k /\ ring_order k z = N /\
     (!t. t IN modular_primcosetreps N
          ==> laurent_zpoly2 k c m (laurent_qexpand k N (modular_jq k))
                (laurent_cosetconj k z (modular_jq k) t) =
              ring_0 (laurent_field k)) /\
     ring_homomorphism(laurent_field k,laurent_field k) g /\
     (!x x'. x IN ring_carrier(laurent_field k) /\
             x' IN ring_carrier(laurent_field k) /\ g x = g x' ==> x = x') /\
     y IN ring_carrier(laurent_field k) /\
     laurent_zpoly2 k c m (g (laurent_qexpand k N (modular_jq k))) y =
     ring_0 (laurent_field k)
     ==> ?t. t IN modular_primcosetreps N /\
             y = g (laurent_cosetconj k z (modular_jq k) t)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `dedekind_psi N <= m` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(c:num->num->int) (dedekind_psi N) 0 = &1` ASSUME_TAC
    THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_MESON_TAC[INT_ARITH `~(&1:int = &0)`];
    ALL_TAC] THEN
  MP_TAC(SPEC `k:A ring` MODULAR_JQ) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `laurent_coeff k (-- &1:int) (modular_jq k) = ring_1 (k:A ring) /\
    !i:int. i < -- &1 ==> laurent_coeff k i (modular_jq k) = ring_0 k`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `k:A ring` MODULAR_JQ) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[INT_ARITH `-- &1 + &1 = (&0:int)`; INT_LE_REFL;
                NUM_OF_INT_OF_NUM; MODULAR_JNUM_0; RING_OF_INT_1] THEN
    X_GEN_TAC `i:int` THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(&0 <= (i:int) + &1)` ASSUME_TAC THENL
     [UNDISCH_TAC `(i:int) < -- &1` THEN INT_ARITH_TAC;
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`; `modular_jq (k:A ring)`]
    LAURENT_QEXPAND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `!x. x IN ring_carrier(laurent_field k)
                    ==> (g:(((1->num)->A)#((1->num)->A)->bool)->
                         (((1->num)->A)#((1->num)->A)->bool)) x IN
                        ring_carrier(laurent_field k)` ASSUME_TAC THENL
   [X_GEN_TAC `x:((1->num)->A)#((1->num)->A)->bool` THEN DISCH_TAC THEN
    UNDISCH_TAC `ring_homomorphism(laurent_field k,laurent_field k)
      (g:(((1->num)->A)#((1->num)->A)->bool)->
         (((1->num)->A)#((1->num)->A)->bool))` THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `c:num->num->int`; `m:num`; `dedekind_psi N`;
                 `(g:(((1->num)->A)#((1->num)->A)->bool)->
                   (((1->num)->A)#((1->num)->A)->bool))
                  (laurent_qexpand k N (modular_jq (k:A ring)))`]
    LAURENT_ZPOLY2_SLICE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `P = \v:1->num. ring_sum (laurent_field k) (0..m)
          (\b. ring_mul (laurent_field k)
                (laurent_const k (ring_of_int k ((c:num->num->int) (v one) b)))
                (ring_pow (laurent_field k)
                  (g (laurent_qexpand k N (modular_jq (k:A ring)))) b))` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (MP_TAC o SPEC `dedekind_psi N`) ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`k:A ring`; `c:num->num->int`; `m:num`; `dedekind_psi N`;
                 `(g:(((1->num)->A)#((1->num)->A)->bool)->
                   (((1->num)->A)#((1->num)->A)->bool))
                  (laurent_qexpand k N (modular_jq (k:A ring)))`]
    LAURENT_ZPOLY2_SLICE_MONIC_COEFF) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `poly_deg (laurent_field k) (P:(1->num)->(((1->num)->A)#((1->num)->A)->bool))
    = dedekind_psi N`
  ASSUME_TAC THENL
   [MATCH_MP_TAC POLY_DEG_EQ_FROM_LE THEN
    ASM_REWRITE_TAC[GSYM POLY_RING_CLAUSES] THEN
    ASM_SIMP_TAC[LAURENT_FIELD; FIELD_NONTRIVIAL] THEN
    UNDISCH_TAC
     `(P:(1->num)->(((1->num)->A)#((1->num)->A)->bool)) IN
      ring_carrier(poly_ring (laurent_field k) (:1))` THEN
    SIMP_TAC[POLY_RING_CLAUSES; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN modular_primcosetreps N
        ==> laurent_cosetconj k z (modular_jq k) t IN
            ring_carrier(laurent_field (k:A ring))`
  ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`a:num`; `b:num`; `d:num`] THEN
    ASM_SIMP_TAC[IN_MODULAR_PRIMCOSETREPS] THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(a = 0)` ASSUME_TAC THENL
     [ASM_SMT_TAC[MULT_CLAUSES]; ALL_TAC] THEN
    SUBGOAL_THEN `~(z = ring_0 (k:A ring))` ASSUME_TAC THENL
     [DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `z:A`; `N:num`] RING_ORDER_EQ_LEAST) THEN
      ASM_REWRITE_TAC[RING_POW_ZERO] THEN ASM_SMT_TAC[FIELD_NONTRIVIAL];
      ALL_TAC] THEN
    ASM_SIMP_TAC[LAURENT_COSETCONJ_TRIPLE; LAURENT_COEFF_COSETSUBST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `monic (laurent_field k)
     (P:(1->num)->(((1->num)->A)#((1->num)->A)->bool))`
  ASSUME_TAC THENL
   [REWRITE_TAC[monic; ASSUME
     `poly_deg (laurent_field k)
       (P:(1->num)->(((1->num)->A)#((1->num)->A)->bool)) = dedekind_psi N`] THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`laurent_field (k:A ring)`;
                 `P:(1->num)->(((1->num)->A)#((1->num)->A)->bool)`;
                 `\t. (g:(((1->num)->A)#((1->num)->A)->bool)->
                       (((1->num)->A)#((1->num)->A)->bool))
                      (laurent_cosetconj k z (modular_jq k) t)`;
                 `modular_primcosetreps N`] MONIC_POLY_EQ_ROOTS_PRODUCT) THEN
  ASM_SIMP_TAC[CARD_MODULAR_PRIMCOSETREPS; LAURENT_FIELD;
               FIELD_IMP_INTEGRAL_DOMAIN; FINITE_MODULAR_PRIMCOSETREPS] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `t:num#num#num` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `k:A ring`;
        `g:(((1->num)->A)#((1->num)->A)->bool)->
           (((1->num)->A)#((1->num)->A)->bool)`; `c:num->num->int`; `m:num`;
        `laurent_qexpand k N (modular_jq (k:A ring))`;
        `laurent_cosetconj k z (modular_jq (k:A ring)) t`]
        RING_HOMOMORPHISM_LAURENT_ZPOLY2) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_0];
      MAP_EVERY X_GEN_TAC [`t:num#num#num`; `t':num#num#num`] THEN
      STRIP_TAC THEN MATCH_MP_TAC LAURENT_COSETCONJ_INJ THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `N:num`; `z:A`;
        `modular_jq (k:A ring)`] THEN
      ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL [ASM_SMT_TAC[FIELD_NONTRIVIAL]; ALL_TAC] THEN
      MATCH_MP_TAC(ASSUME
       `!x x'. x IN ring_carrier(laurent_field k) /\
               x' IN ring_carrier(laurent_field k) /\
               (g:(((1->num)->A)#((1->num)->A)->bool)->
                  (((1->num)->A)#((1->num)->A)->bool)) x = g x'
               ==> x = x'`) THEN
      ASM_SIMP_TAC[]];
    DISCH_TAC] THEN
  UNDISCH_TAC
   `laurent_zpoly2 k c m (g (laurent_qexpand k N (modular_jq (k:A ring)))) y =
    ring_0 (laurent_field k)` THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV)
    [GSYM(MATCH_MP (ASSUME
     `!y. y IN ring_carrier (laurent_field k)
          ==> poly_eval (laurent_field k)
                (P:(1->num)->(((1->num)->A)#((1->num)->A)->bool)) y =
              laurent_zpoly2 k c m
                (g (laurent_qexpand k N (modular_jq (k:A ring)))) y`)
     (ASSUME `(y:((1->num)->A)#((1->num)->A)->bool) IN
              ring_carrier(laurent_field k)`))]) THEN
  ASM_REWRITE_TAC[] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) POLY_EVAL_RING_PRODUCT o
    lhand o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_MODULAR_PRIMCOSETREPS] THEN
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[POLY_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV] THEN
    MATCH_MP_TAC RING_POLYNOMIAL_SUB THEN
    ASM_SIMP_TAC[RING_POLYNOMIAL_VAR; RING_POLYNOMIAL_CONST];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN modular_primcosetreps N
        ==> poly_eval (laurent_field k)
             (poly_sub (laurent_field k) (poly_var (laurent_field k) one)
               (poly_const (laurent_field k)
                 (g (laurent_cosetconj k z (modular_jq k) t)))) y =
            ring_sub (laurent_field (k:A ring)) y
             (g (laurent_cosetconj k z (modular_jq k) t))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[POLY_EVAL_SUB; RING_POLYNOMIAL_VAR; RING_POLYNOMIAL_CONST;
                 POLY_EVAL_VAR; POLY_EVAL_CONST];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_product (laurent_field k) (modular_primcosetreps N)
     (\a. poly_eval (laurent_field k)
           (poly_sub (laurent_field k) (poly_var (laurent_field k) one)
             (poly_const (laurent_field k)
               (g (laurent_cosetconj k z (modular_jq k) a)))) y) =
    ring_product (laurent_field (k:A ring)) (modular_primcosetreps N)
     (\t. ring_sub (laurent_field k) y
           (g (laurent_cosetconj k z (modular_jq k) t)))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_PRODUCT_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_PRODUCT_EQ_0; LAURENT_FIELD;
               FIELD_IMP_INTEGRAL_DOMAIN; FINITE_MODULAR_PRIMCOSETREPS] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:num#num#num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `t:num#num#num` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`laurent_field (k:A ring)`;
                 `y:((1->num)->A)#((1->num)->A)->bool`;
                 `(g:(((1->num)->A)#((1->num)->A)->bool)->
                   (((1->num)->A)#((1->num)->A)->bool))
                  (laurent_cosetconj k z (modular_jq k) t)`] RING_SUB_EQ_0) THEN
  ASM_SIMP_TAC[]);;

(* A Laurent series w that is the q^b expansion of a coset substitution of
   j, with q^b expansion a coset substitution of j with al * de = b and
   be < de, is j(q^b). *)
let LAURENT_QEXPAND_COSETSUBST_JQ_EQ = prove
 (`!(k:A ring) za zb b al be de al' be' w.
     field k /\ za IN ring_carrier k /\ ~(za = ring_0 k) /\
     zb IN ring_carrier k /\ ~(zb = ring_0 k) /\
     ~(b = 0) /\ ~(al' = 0) /\ al * de = b /\ be < de /\
     w IN ring_carrier(laurent_field k) /\
     laurent_qexpand k b w = laurent_cosetsubst k zb al be (modular_jq k) /\
     w = laurent_qexpand k b (laurent_cosetsubst k za al' be' (modular_jq k))
     ==> w = laurent_qexpand k b (modular_jq k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(al = 0) /\ ~(de = 0)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[MULT_CLAUSES]; ALL_TAC] THEN
  MP_TAC(SPEC `k:A ring` MODULAR_JQ) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `laurent_coeff k (-- &1:int) (modular_jq k) = ring_1 (k:A ring) /\
    !i:int. i < -- &1 ==> laurent_coeff k i (modular_jq k) = ring_0 k`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `k:A ring` MODULAR_JQ) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[INT_ARITH `-- &1 + &1 = (&0:int)`; INT_LE_REFL;
                NUM_OF_INT_OF_NUM; MODULAR_JNUM_0; RING_OF_INT_1] THEN
    X_GEN_TAC `i:int` THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(&0 <= (i:int) + &1)` ASSUME_TAC THENL
     [UNDISCH_TAC `(i:int) < -- &1` THEN INT_ARITH_TAC;
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c x. c IN ring_carrier k /\ ~(c = ring_0 k)
          ==> ~(ring_mul k (group_inv (unit_group k) (ring_pow k c x))
                  (laurent_coeff k (-- &1:int) (modular_jq k)) =
                ring_0 (k:A ring))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ring_pow k c x IN group_carrier(unit_group (k:A ring))`
    ASSUME_TAC THENL
     [REWRITE_TAC[CONJUNCT1 UNIT_GROUP; IN_ELIM_THM] THEN
      MATCH_MP_TAC RING_UNIT_POW THEN ASM_SIMP_TAC[FIELD_UNIT];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`unit_group(k:A ring)`; `ring_pow k c x:A`] GROUP_INV) THEN
    ASM_REWRITE_TAC[CONJUNCT1 UNIT_GROUP; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[FIELD_UNIT] THEN STRIP_TAC THEN
    UNDISCH_TAC `ring_mul k (group_inv (unit_group k) (ring_pow k c x))
                  (laurent_coeff k (-- &1:int) (modular_jq k)) =
                ring_0 (k:A ring)` THEN
    ASM_SIMP_TAC[RING_MUL_RID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `zb:A`; `modular_jq (k:A ring)`; `al:num`;
                 `be:num`] LAURENT_COSETSUBST_COEFF_LOW) THEN
  MP_TAC(ISPECL [`k:A ring`; `za:A`; `modular_jq (k:A ring)`; `al':num`;
                 `be':num`] LAURENT_COSETSUBST_COEFF_LOW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "B1") (LABEL_TAC "B2")) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "A1") (LABEL_TAC "A2")) THEN
  MP_TAC(ISPECL [`k:A ring`; `za:A`; `al':num`; `be':num`;
                 `modular_jq (k:A ring)`] LAURENT_COEFF_COSETSUBST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `laurent_cosetsubst k zb al be (modular_jq k) =
    laurent_qexpand k ((b:num) * b)
      (laurent_cosetsubst k za al' be' (modular_jq (k:A ring)))`
  (LABEL_TAC "E") THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl) o
      check (fun th -> rand(concl th) =
        `laurent_cosetsubst k zb al be (modular_jq (k:A ring))`)) THEN
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THEN
    MATCH_MP_TAC LAURENT_QEXPAND_QEXPAND THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `(b:num) * b`;
     `laurent_cosetsubst k za al' be' (modular_jq (k:A ring))`]
    LAURENT_QEXPAND) THEN
  ASM_REWRITE_TAC[MULT_EQ_0] THEN DISCH_THEN(LABEL_TAC "C" o CONJUNCT2) THEN
  SUBGOAL_THEN `&0 < &(b * b):int` ASSUME_TAC THENL
   [REWRITE_TAC[INT_OF_NUM_LT; LT_NZ; MULT_EQ_0] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(al:num) * al = (b * b) * (al' * al')` ASSUME_TAC THENL
   [REWRITE_TAC[ARITH_RULE `(x:num) = y <=> ~(x < y) /\ ~(y < x)`] THEN
    CONJ_TAC THEN DISCH_TAC THENL
     [REMOVE_THEN "E" (MP_TAC o AP_TERM
       `laurent_coeff (k:A ring) (--(&((b * b) * (al' * al'))):int)`) THEN
      SUBGOAL_THEN `--(&((b * b) * (al' * al'))) < --(&(al * al)):int`
      ASSUME_TAC THENL
       [REWRITE_TAC[INT_LT_NEG2; INT_OF_NUM_LT] THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      USE_THEN "A1" (fun th -> REWRITE_TAC[MATCH_MP th (ASSUME
       `--(&((b * b) * (al' * al'))) < --(&(al * al)):int`)]) THEN
      USE_THEN "C" (fun th -> REWRITE_TAC[th]) THEN
      SUBGOAL_THEN
       `--(&((b * b) * (al' * al'))):int = &(b * b) * --(&(al' * al'))`
      SUBST1_TAC THENL
       [REWRITE_TAC[INT_MUL_RNEG; INT_OF_NUM_MUL]; ALL_TAC] THEN
      REWRITE_TAC[INTEGER_RULE `(d:int) divides d * x`] THEN
      ASM_SIMP_TAC[INT_DIV_MUL; INT_LT_IMP_NE] THEN
      USE_THEN "B2" (fun th -> REWRITE_TAC[th]) THEN
      ASM_SMT_TAC[];
      REMOVE_THEN "E" (MP_TAC o AP_TERM
       `laurent_coeff (k:A ring) (--(&(al * al)):int)`) THEN
      USE_THEN "A2" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "C" (fun th -> REWRITE_TAC[th]) THEN
      COND_CASES_TAC THENL [ALL_TAC; ASM_SMT_TAC[]] THEN
      FIRST_X_ASSUM(X_CHOOSE_TAC `x:int` o REWRITE_RULE[int_divides]) THEN
      ASM_SIMP_TAC[INT_DIV_MUL; INT_LT_IMP_NE] THEN
      SUBGOAL_THEN `x < --(&(al' * al')):int` ASSUME_TAC THENL
       [MP_TAC(ISPECL [`x:int`; `--(&(al' * al')):int`; `&(b * b):int`]
          INT_LT_LMUL_EQ) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
          lhs(concl th) = `--(&(al * al)):int`)) THEN
        REWRITE_TAC[INT_MUL_RNEG; INT_OF_NUM_MUL; INT_LT_NEG2;
                    INT_OF_NUM_LT] THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      USE_THEN "B1" (fun th -> ASM_SIMP_TAC[th]) THEN
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(al:num) = b * al'` ASSUME_TAC THENL
   [MATCH_MP_TAC(ARITH_RULE `~((x:num) < y) /\ ~(y < x) ==> x = y`) THEN
    CONJ_TAC THEN DISCH_TAC THENL
     [MP_TAC(SPECL [`al:num`; `(b:num) * al'`; `al:num`; `(b:num) * al'`]
         LT_MULT2);
      MP_TAC(SPECL [`(b:num) * al'`; `al:num`; `(b:num) * al'`; `al:num`]
         LT_MULT2)] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(al:num) * al = (b * b) * (al' * al')` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `al' * de = 1` ASSUME_TAC THENL
   [UNDISCH_TAC `(al:num) * de = b` THEN ASM_REWRITE_TAC[GSYM MULT_ASSOC] THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM MULT_CLAUSES] THEN
    ASM_REWRITE_TAC[EQ_MULT_LCANCEL];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MULT_EQ_1]) THEN
  SUBGOAL_THEN `be = 0` SUBST_ALL_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC
   `laurent_cosetsubst k zb al 0 (modular_jq k) =
    laurent_qexpand k ((b:num) * b)
      (laurent_cosetsubst k za al' be' (modular_jq (k:A ring)))` THEN
  ASM_REWRITE_TAC[LAURENT_COSETSUBST; MULT_CLAUSES; ring_pow] THEN
  ASM_SIMP_TAC[LAURENT_QTWIST_1] THEN DISCH_TAC THEN
  AP_TERM_TAC THEN
  MATCH_MP_TAC LAURENT_QEXPAND_INJECTIVE THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `(b:num) * b`] THEN
  ASM_REWRITE_TAC[MULT_EQ_0] THEN
  UNDISCH_TAC
   `laurent_cosetsubst k za al' be' (modular_jq (k:A ring)) IN
    ring_carrier(laurent_field k)` THEN
  ASM_REWRITE_TAC[LAURENT_COSETSUBST; MULT_CLAUSES]);;

(* For a * b = N with 1 < a and 1 < b, a ring homomorphism s from the
   function field of X_0(N) into the Laurent field with s j = j(q^N) and
   s j(q^N) = j sends j(q^a) to j(q^b). *)
let FRICKE_AUT_QEXPAND_EQ = prove
 (`!N s a b.
     a * b = N /\ 1 < a /\ 1 < b /\
     ring_homomorphism(x0_function_field rational_field N,
                       laurent_field rational_field) s /\
     laurent_qexpand rational_field a (modular_jq rational_field) IN
     ring_carrier(x0_function_field rational_field N) /\
     s (modular_jq rational_field) =
     laurent_qexpand rational_field N (modular_jq rational_field) /\
     s (laurent_qexpand rational_field N (modular_jq rational_field)) =
     modular_jq rational_field
     ==> s (laurent_qexpand rational_field a (modular_jq rational_field)) =
         laurent_qexpand rational_field b (modular_jq rational_field)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(a = 0) /\ ~(b = 0) /\ ~(N = 0)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[MULT_EQ_0; ARITH_RULE `1 < x ==> ~(x = 0)`]; ALL_TAC] THEN
  ASSUME_TAC FIELD_RATIONAL_FIELD THEN
  MP_TAC(ISPECL [`rational_field`; `N:num`] MODULAR_JQ_IN_X0_FUNCTION_FIELD)
      THEN
  MP_TAC(ISPECL [`rational_field`; `N:num`]
    MODULAR_JQN_IN_X0_FUNCTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `!n. laurent_const rational_field (ring_of_int rational_field n) =
        ring_of_int (laurent_field rational_field) n`
  ASSUME_TAC THENL
   [MP_TAC(CONJUNCT1(MATCH_MP LAURENT_CONST FIELD_RATIONAL_FIELD)) THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_RING_OF_INT) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(c:num->num->int) m x y.
      x IN ring_carrier(x0_function_field rational_field N) /\
      y IN ring_carrier(x0_function_field rational_field N) /\
      laurent_zpoly2 rational_field c m x y =
      ring_0 (laurent_field rational_field)
      ==> laurent_zpoly2 rational_field c m (s x) (s y) =
          ring_0 (laurent_field rational_field)`
  (LABEL_TAC "S") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`rational_field`;
      `IMAGE (laurent_const rational_field) (ring_carrier rational_field)
       UNION {modular_jq rational_field,
              laurent_qexpand rational_field N (modular_jq rational_field)}`;
      `laurent_field rational_field`;
      `s:(((1->num)->real)#((1->num)->real)->bool)->
         (((1->num)->real)#((1->num)->real)->bool)`;
      `c:num->num->int`; `m:num`;
      `x:((1->num)->real)#((1->num)->real)->bool`;
      `y:((1->num)->real)#((1->num)->real)->bool`]
     LAURENT_ZPOLY2_SUBFIELD_HOMOMORPHIC_IMAGE) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[x0_function_field]) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_0 o check (fun th ->
      is_comb(concl th) && fst(strip_comb(concl th)) = `ring_homomorphism:
       ((((1->num)->real)#((1->num)->real)->bool)ring#
        (((1->num)->real)#((1->num)->real)->bool)ring)->
       ((((1->num)->real)#((1->num)->real)->bool)->
        (((1->num)->real)#((1->num)->real)->bool))->bool`)) THEN
    REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[LAURENT_ZPOLY2] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC `rational_field` MODULAR_JQ) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(SPEC `a:num` MODULAR_POLYNOMIAL_DATA_NONEMPTY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ca:num->num->int`
   (X_CHOOSE_THEN `ma:num` STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPEC `b:num` MODULAR_POLYNOMIAL_DATA_NONEMPTY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `cb:num->num->int`
   (X_CHOOSE_THEN `mb:num` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `laurent_zpoly2 rational_field ca ma
     (laurent_qexpand rational_field N (modular_jq rational_field))
     (s (laurent_qexpand rational_field a (modular_jq rational_field))) =
    ring_0 (laurent_field rational_field)`
  (LABEL_TAC "F2") THENL
   [SUBST1_TAC(SYM(ASSUME `s (modular_jq rational_field) =
      laurent_qexpand rational_field N (modular_jq rational_field)`)) THEN
    USE_THEN "S" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN ring_carrier(laurent_field rational_field) /\
          y IN ring_carrier(laurent_field rational_field)
          ==> laurent_zpoly2 rational_field cb mb x y =
              laurent_zpoly2 rational_field cb mb y x`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC LAURENT_ZPOLY2_SWAP_OF_COEFF_SWAP THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MODULAR_POLYNOMIAL_DATA_COEFF_SWAP THEN
    MAP_EVERY EXISTS_TAC [`b:num`; `mb:num`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_zpoly2 rational_field cb mb
     (laurent_qexpand rational_field N (modular_jq rational_field))
     (laurent_qexpand rational_field a (modular_jq rational_field)) =
    ring_0 (laurent_field rational_field)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `laurent_qexpand rational_field N (modular_jq rational_field) =
      laurent_qexpand rational_field a
       (laurent_qexpand rational_field b (modular_jq rational_field))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[LAURENT_QEXPAND_QEXPAND]; ALL_TAC] THEN
    MP_TAC(ISPECL [`rational_field`; `cb:num->num->int`; `mb:num`; `a:num`;
      `laurent_qexpand rational_field b (modular_jq rational_field)`;
      `modular_jq rational_field`] LAURENT_QEXPAND_ZPOLY2) THEN
    ASM_SIMP_TAC[LAURENT_QEXPAND] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    W(MP_TAC o PART_MATCH (lhand o rand) (ASSUME
     `!x y. x IN ring_carrier(laurent_field rational_field) /\
            y IN ring_carrier(laurent_field rational_field)
            ==> laurent_zpoly2 rational_field cb mb x y =
                laurent_zpoly2 rational_field cb mb y x`) o rand o lhand o snd)
    THEN ASM_SIMP_TAC[LAURENT_QEXPAND] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_zpoly2 rational_field cb mb (modular_jq rational_field)
     (s (laurent_qexpand rational_field a (modular_jq rational_field))) =
    ring_0 (laurent_field rational_field)`
  (LABEL_TAC "F1") THENL
   [SUBST1_TAC(SYM(ASSUME `s (laurent_qexpand rational_field N
      (modular_jq rational_field)) = modular_jq rational_field`)) THEN
    USE_THEN "S" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `E = laurent_coeffmap (rational_field,complex_ring) Cx` THEN
  SUBGOAL_THEN
   `ring_homomorphism(laurent_field rational_field,laurent_field complex_ring)
      (E:(((1->num)->real)#((1->num)->real)->bool)->(((1->num)->complex)#((1->
          num)->complex)->bool))`
  ASSUME_TAC THENL
   [EXPAND_TAC "E" THEN MATCH_MP_TAC RING_HOMOMORPHISM_LAURENT_COEFFMAP THEN
    REWRITE_TAC[FIELD_RATIONAL_FIELD; FIELD_COMPLEX_RING;
                RING_HOMOMORPHISM_RATIONAL_COMPLEX_CX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(E:(((1->num)->real)#((1->num)->real)->bool)->(((1->num)->complex)#((1->
       num)->complex)->bool)) (modular_jq rational_field) = modular_jq
           complex_ring /\
    !n z. ~(n = 0) /\ z IN ring_carrier(laurent_field rational_field)
          ==> (E:(((1->num)->real)#((1->num)->real)->bool)->(((1->num)->
              complex)#((1->num)->complex)->bool)) (laurent_qexpand
                  rational_field n z) =
              laurent_qexpand complex_ring n (E z)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "E" THEN
    SIMP_TAC[MODULAR_JQ_COEFFMAP; LAURENT_COEFFMAP_QEXPAND;
             FIELD_RATIONAL_FIELD; FIELD_COMPLEX_RING;
             RING_HOMOMORPHISM_RATIONAL_COMPLEX_CX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `s (laurent_qexpand rational_field a (modular_jq rational_field)) IN
    ring_carrier(laurent_field rational_field)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ring_homomorphism(x0_function_field rational_field N,
                       laurent_field rational_field) s` THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `Y = (E:(((1->num)->real)#((1->num)->real)->bool)->(((1->num)->complex)#((1->
       num)->complex)->bool)) (s (laurent_qexpand rational_field a
                         (modular_jq rational_field)))` THEN
  SUBGOAL_THEN `Y IN ring_carrier(laurent_field complex_ring)` ASSUME_TAC
  THENL
   [EXPAND_TAC "Y" THEN UNDISCH_TAC
     `ring_homomorphism(laurent_field rational_field,laurent_field complex_ring)
      (E:(((1->num)->real)#((1->num)->real)->bool)->(((1->num)->complex)#((1->
          num)->complex)->bool))` THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC `complex_ring` MODULAR_JQ) THEN
  REWRITE_TAC[FIELD_COMPLEX_RING] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `laurent_zpoly2 complex_ring cb mb (modular_jq complex_ring) Y =
    ring_0 (laurent_field complex_ring) /\
    laurent_zpoly2 complex_ring ca ma
     (laurent_qexpand complex_ring N (modular_jq complex_ring)) Y =
    ring_0 (laurent_field complex_ring)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Y" THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`rational_field`; `complex_ring`; `E:(((1->num)->real)#
         ((1->num)->real)->bool)->(((1->num)->complex)#((1->num)->complex)->
             bool)`;
        `cb:num->num->int`; `mb:num`; `modular_jq rational_field`;
        `s (laurent_qexpand rational_field a (modular_jq rational_field)):(((1->
            num)->real)#((1->num)->real)->bool)`]
        RING_HOMOMORPHISM_LAURENT_ZPOLY2);
      MP_TAC(ISPECL [`rational_field`; `complex_ring`; `E:(((1->num)->real)#
          ((1->num)->real)->bool)->(((1->num)->complex)#((1->num)->complex)->
              bool)`;
        `ca:num->num->int`; `ma:num`;
        `laurent_qexpand rational_field N (modular_jq rational_field)`;
        `s (laurent_qexpand rational_field a (modular_jq rational_field)):(((1->
            num)->real)#((1->num)->real)->bool)`]
        RING_HOMOMORPHISM_LAURENT_ZPOLY2)] THEN
    ASM_SIMP_TAC[FIELD_COMPLEX_RING; LAURENT_QEXPAND] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!z:complex. z IN ring_carrier complex_ring /\
     ring_order complex_ring z = b ==> ~(z = ring_0 complex_ring)` ASSUME_TAC
  THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`complex_ring`; `z:complex`; `b:num`] RING_ORDER_EQ_LEAST)
        THEN
    ASM_REWRITE_TAC[RING_POW_ZERO] THEN ASM_MESON_TAC[FIELD_NONTRIVIAL;
        FIELD_COMPLEX_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN `!z:complex. z IN ring_carrier complex_ring /\
     ring_order complex_ring z = a ==> ~(z = ring_0 complex_ring)` ASSUME_TAC
  THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`complex_ring`; `z:complex`; `a:num`] RING_ORDER_EQ_LEAST)
        THEN
    ASM_REWRITE_TAC[RING_POW_ZERO] THEN ASM_SMT_TAC[FIELD_NONTRIVIAL;
        FIELD_COMPLEX_RING];
    ALL_TAC] THEN
  MP_TAC(SPECL [`b:num`; `cb:num->num->int`; `mb:num`]
    MODULAR_POLYNOMIAL_DATA_EXISTS_PRIM_ROOT_ISROOT_COSETCONJ_COMPLEX) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `zb:complex` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`complex_ring`; `b:num`; `cb:num->num->int`; `mb:num`;
    `zb:complex`; `I:(((1->num)->complex)#((1->num)->complex)->bool)->(((1->
        num)->complex)#((1->num)->complex)->bool)`; `laurent_qexpand
            complex_ring b Y`]
    MODULAR_POLYNOMIAL_DATA_ROOT_COSETCONJ) THEN
  ASM_SIMP_TAC[FIELD_COMPLEX_RING; RING_HOMOMORPHISM_I; I_THM;
               LAURENT_QEXPAND] THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL [`complex_ring`; `cb:num->num->int`; `mb:num`; `b:num`;
      `modular_jq complex_ring`; `Y:(((1->num)->complex)#((1->num)->complex)->
          bool)`] LAURENT_QEXPAND_ZPOLY2) THEN
    ASM_SIMP_TAC[FIELD_COMPLEX_RING] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND; FIELD_COMPLEX_RING];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:num#num#num` MP_TAC) THEN
  SPEC_TAC(`t:num#num#num`,`t:num#num#num`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`al:num`; `be:num`; `de:num`] THEN
  ASM_SIMP_TAC[IN_MODULAR_PRIMCOSETREPS] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(al = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[MULT_CLAUSES]; ALL_TAC] THEN
  MP_TAC(SPECL [`a:num`; `ca:num->num->int`; `ma:num`]
    MODULAR_POLYNOMIAL_DATA_EXISTS_PRIM_ROOT_ISROOT_COSETCONJ_COMPLEX) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `za:complex` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`complex_ring`; `a:num`; `ca:num->num->int`; `ma:num`;
    `za:complex`; `laurent_qexpand complex_ring b`; `Y:(((1->num)->complex)#
        ((1->num)->complex)->bool)`]
    MODULAR_POLYNOMIAL_DATA_ROOT_COSETCONJ) THEN
  ASM_SIMP_TAC[FIELD_COMPLEX_RING; RING_HOMOMORPHISM_LAURENT_QEXPAND;
               LAURENT_QEXPAND_QEXPAND] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC LAURENT_QEXPAND_INJECTIVE THEN
      MAP_EVERY EXISTS_TAC [`complex_ring`; `b:num`] THEN
      ASM_REWRITE_TAC[FIELD_COMPLEX_RING];
      ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t':num#num#num` MP_TAC) THEN
  SPEC_TAC(`t':num#num#num`,`t':num#num#num`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`al':num`; `be':num`; `de':num`] THEN
  ASM_SIMP_TAC[IN_MODULAR_PRIMCOSETREPS] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(al' = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[MULT_CLAUSES]; ALL_TAC] THEN
  MP_TAC(ISPECL [`complex_ring`; `za:complex`; `zb:complex`; `b:num`;
    `al:num`; `be:num`; `de:num`; `al':num`; `be':num`; `Y:(((1->num)->complex)#
        ((1->num)->complex)->bool)`]
    LAURENT_QEXPAND_COSETSUBST_JQ_EQ) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LAURENT_COSETCONJ]) THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  EXPAND_TAC "Y" THEN DISCH_TAC THEN
  MATCH_MP_TAC(ISPEC `rational_field` LAURENT_COEFF_EQ) THEN
  ASM_SIMP_TAC[LAURENT_QEXPAND] THEN X_GEN_TAC `i:int` THEN
  REWRITE_TAC[GSYM CX_INJ] THEN
  MP_TAC(ISPECL [`rational_field`; `complex_ring`; `Cx`]
    LAURENT_COEFFMAP) THEN
  REWRITE_TAC[FIELD_RATIONAL_FIELD; FIELD_COMPLEX_RING;
              RING_HOMOMORPHISM_RATIONAL_COMPLEX_CX] THEN
  DISCH_TAC THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(CONJUNCT2(MATCH_MP th
   (ASSUME `s (laurent_qexpand rational_field a (modular_jq rational_field)) IN
            ring_carrier(laurent_field rational_field)`)))]) THEN
  MP_TAC(ISPECL [`rational_field`; `b:num`; `modular_jq rational_field`]
    LAURENT_QEXPAND) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> FIRST_ASSUM(fun th' ->
    REWRITE_TAC[GSYM(CONJUNCT2(MATCH_MP th' (CONJUNCT1 th)))])) THEN
  MP_TAC(ISPECL [`complex_ring`; `b:num`; `modular_jq complex_ring`]
    LAURENT_QEXPAND) THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th]) THEN
  COND_CASES_TAC THENL
   [SUBST1_TAC(SYM(ASSUME
     `E (modular_jq rational_field) = modular_jq complex_ring`)) THEN
    EXPAND_TAC "E" THEN ASM_SIMP_TAC[];
    REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_HOMOMORPHISM_0
        THEN
    REWRITE_TAC[RING_HOMOMORPHISM_RATIONAL_COMPLEX_CX]]);;

(* For every nonzero level N there is a Fricke automorphism of the full
   modular function field of level N: the identity for N = 1, and for
   N > 1 the automorphism swapping j and j(q^N) given by the irreducible
   modular polynomial data (EXISTS_FRICKE_AUT_OF_MODULAR_POLYNOMIAL_DATA),
   which sends j(q^a) to j(q^b) for a * b = N (FRICKE_AUT_QEXPAND_EQ). *)
let EXISTS_FRICKE_AUT_FULL_NONZERO = prove
 (`!N. ~(N = 0)
       ==> ?s. s IN group_carrier
                 (galois_group
                   (rational_field,x0_function_field_full rational_field N)
                   (laurent_const rational_field)) /\
               is_fricke_aut_full N s`,
  GEN_TAC THEN DISCH_TAC THEN
  ASM_CASES_TAC `N = 1` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    EXISTS_TAC
     `group_id(galois_group
                (rational_field,x0_function_field_full rational_field 1)
                (laurent_const rational_field))` THEN
    REWRITE_TAC[GROUP_ID] THEN
    REWRITE_TAC[GALOIS_GROUP; is_fricke_aut_full; MULT_EQ_1; I_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `1 < N` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `N:num` EXISTS_MODULAR_POLYNOMIAL_DATA_PHI_IRREDUCIBLE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`N:num`; `c:num->num->int`; `m:num`;
    `P:(1->num)->(((1->num)->real)#((1->num)->real)->bool)`]
    EXISTS_FRICKE_AUT_OF_MODULAR_POLYNOMIAL_DATA) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC LAURENT_ZPOLY2_SWAP_OF_COEFF_SWAP THEN
    ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN
    MATCH_MP_TAC MODULAR_POLYNOMIAL_DATA_COEFF_SWAP THEN
    MAP_EVERY EXISTS_TAC [`N:num`; `m:num`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM X0_FUNCTION_FIELD_EQ_FULL] THEN
  MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `s:(((1->num)->real)#((1->num)->real)->bool)->
               (((1->num)->real)#((1->num)->real)->bool)` THEN
  REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[is_fricke_aut_full] THEN
  MAP_EVERY X_GEN_TAC [`a:num`; `b:num`] THEN STRIP_TAC THEN
  ASM_CASES_TAC `a = 1` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[MULT_CLAUSES]) THEN
    ASM_SIMP_TAC[MODULAR_JQN_ONE; FIELD_RATIONAL_FIELD];
    ALL_TAC] THEN
  ASM_CASES_TAC `b = 1` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[MULT_CLAUSES]) THEN
    ASM_SIMP_TAC[MODULAR_JQN_ONE; FIELD_RATIONAL_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(x0_function_field rational_field N,
                      laurent_field rational_field) s`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(s:(((1->num)->real)#((1->num)->real)->bool)->
         (((1->num)->real)#((1->num)->real)->bool)) = I o s`
    SUBST1_TAC THENL [REWRITE_TAC[I_O_ID]; ALL_TAC] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `x0_function_field rational_field N` THEN
    ASM_SIMP_TAC[GSYM ring_endomorphism;
                 RING_AUTOMORPHISM_IMP_ENDOMORPHISM] THEN
    REWRITE_TAC[x0_function_field; RING_HOMOMORPHISM_SUBFIELD_INCLUSION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_qexpand rational_field a (modular_jq rational_field) IN
    ring_carrier(x0_function_field rational_field N)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[X0_FUNCTION_FIELD_EQ_FULL] THEN
    REWRITE_TAC[x0_function_field_full] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
    ASM_SIMP_TAC[LAURENT_QEXPAND; MODULAR_JQ; FIELD_RATIONAL_FIELD] THEN
    REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN DISJ2_TAC THEN
    EXISTS_TAC `a:num` THEN ASM_REWRITE_TAC[divides] THEN
    EXISTS_TAC `b:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC FRICKE_AUT_QEXPAND_EQ THEN EXISTS_TAC `N:num` THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

the_interface := modcurve_frickefullnz_saved_interface;;
