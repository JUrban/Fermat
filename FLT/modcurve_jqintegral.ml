(* ========================================================================= *)
(* Integrality of the q-expansion of a Gamma0(l)-invariant function over     *)
(* Q[jq]: the Laurent slots of the q-expansions at the two cusps, descent    *)
(* of the coefficients of their product polynomial to the rationals, the     *)
(* coset polynomial of F and its SL2(Z)-invariance, and the monic            *)
(* polynomial over Q[jq] that kills f.                                       *)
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

let modcurve_jqintegral_saved_interface = !the_interface;;

prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* A Laurent series realized at height 1 by family_sums of q-parameter terms *)
(* gives the same function by its q-expansion of level l at height l.        *)
(* ------------------------------------------------------------------------- *)

let HASSUM_QPARAM_QEXPAND_CONVERSE = prove
 (`!(l:num) x (f:complex->complex).
        ~(l = 0) /\ x IN ring_carrier(laurent_field complex_ring) /\
        (!z. z IN upper_halfplane
             ==> ((\m:int. laurent_coeff complex_ring m x *
                           nome (&1) (Cx(real_of_int m) * z))
                  family_sums (f z)) (:int))
        ==> !z. z IN upper_halfplane
                ==> ((\m:int. laurent_coeff complex_ring m
                                (laurent_qexpand complex_ring l x) *
                              nome (&l) (Cx(real_of_int m) * z))
                     family_sums (f z)) (:int)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[LAURENT_QEXPAND; FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES] THEN
  W(MP_TAC o PART_MATCH (lhand o rand)
     (ISPECL [`(:int)`; `IMAGE (\n:int. &l * n) (:int)`] FAMILY_SUMS_SUPERSET)
     o
     rand o snd) THEN
  REWRITE_TAC[SUBSET_UNIV; IN_UNIV; IN_IMAGE] THEN ANTS_TAC THENL
   [X_GEN_TAC `m:int` THEN DISCH_TAC THEN
    SUBGOAL_THEN `~((&l:int) divides m)` (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[int_divides] THEN ASM_MESON_TAC[INT_MUL_SYM]; ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0];
    DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) FAMILY_SUMS_REINDEX o rand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_UNIV] THEN REPEAT GEN_TAC THEN
    MATCH_MP_TAC(INT_RING `~(a:int = &0) ==> a * x = a * y ==> x = y`) THEN
    ASM_REWRITE_TAC[INT_OF_NUM_EQ];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC(ONCE_REWRITE_RULE[IMP_CONJ] FAMILY_SUMS_EQ) THEN
  REWRITE_TAC[IN_UNIV; o_THM] THEN X_GEN_TAC `n:int` THEN
  SUBGOAL_THEN `(&l:int) divides &l * n /\ (&l * n) div &l = n`
   (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC INT_DIVIDES_RMUL THEN REWRITE_TAC[INT_DIVIDES_REFL];
      ASM_SIMP_TAC[INT_DIV_MUL; INT_OF_NUM_EQ]];
    ALL_TAC] THEN
  AP_TERM_TAC THEN REWRITE_TAC[nome] THEN AP_TERM_TAC THEN
  REWRITE_TAC[int_mul_th; int_of_num_th; CX_MUL] THEN
  SUBGOAL_THEN `~(Cx(&l) = Cx(&0))` MP_TAC THENL
   [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; ALL_TAC] THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* Translating z by b multiplies the m-th term of a height-l realization     *)
(* by the root of unity exp(2 pi i b m / l).                                 *)
(* ------------------------------------------------------------------------- *)

let HASSUM_QPARAM_TPOW_TWIST = prove
 (`!(l:num) (b:num) A (G:complex->complex).
      ~(l = 0) /\
      (!z:complex.
         z IN upper_halfplane
         ==> ((\m:int. laurent_coeff complex_ring m A *
                       nome (&l) (Cx(real_of_int m) * z)) family_sums (G z))
              (:int))
      ==> !z:complex.
            z IN upper_halfplane
            ==> ((\m:int. (cexp(Cx(&2) * Cx pi * ii * Cx(&b) *
                                Cx(real_of_int m) / Cx(&l)) *
                           laurent_coeff complex_ring m A) *
                          nome (&l) (Cx(real_of_int m) * z))
                 family_sums (G(z + Cx(&b)))) (:int)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z + Cx(&b)`) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `(z:complex) IN upper_halfplane` THEN
    REWRITE_TAC[upper_halfplane; IN_ELIM_THM; IM_ADD; IM_CX; REAL_ADD_RID];
    ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] FAMILY_SUMS_EQ) THEN
  REWRITE_TAC[IN_UNIV; nome] THEN X_GEN_TAC `m:int` THEN
  MATCH_MP_TAC(prove
   (`!c x y w:complex. x = y + w ==> c * cexp x = (cexp y * c) * cexp w`,
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[CEXP_ADD; COMPLEX_MUL_AC])) THEN
  SUBGOAL_THEN `~(Cx(&(l:num)) = Cx(&0))` MP_TAC THENL
   [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; CONV_TAC COMPLEX_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The coefficients of the product polynomial of the l + 1 Laurent slots     *)
(* (the q-expansion of f and the twists of g by powers of c) are fixed       *)
(* by the twist by c.                                                        *)
(* ------------------------------------------------------------------------- *)

let LAURENT_QSLOTS_PHIPROD_COEFF_QTWIST = prove
 (`!(k:A ring) (h:real->A) l c f g n.
        field k /\ ring_homomorphism(rational_field,k) h /\ prime l /\
        c IN ring_carrier k /\ ring_order k c = l /\
        f IN ring_carrier(laurent_field rational_field) /\
        g IN ring_carrier(laurent_field rational_field)
        ==> laurent_qtwist k c
              (coeff n (laurent_phiprod k l
                (\i. if i = 0
                     then laurent_qexpand k l
                            (laurent_coeffmap (rational_field,k) h f)
                     else laurent_qtwist k (ring_pow k c (i - 1))
                            (laurent_coeffmap (rational_field,k) h g)))) =
            coeff n (laurent_phiprod k l
                (\i. if i = 0
                     then laurent_qexpand k l
                            (laurent_coeffmap (rational_field,k) h f)
                     else laurent_qtwist k (ring_pow k c (i - 1))
                            (laurent_coeffmap (rational_field,k) h g)))`,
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
   `!i. (if i = 0
         then laurent_qexpand k l (laurent_coeffmap (rational_field,k) h f)
         else laurent_qtwist k (ring_pow k c (i - 1))
                (laurent_coeffmap (rational_field,k) (h:real->A) g)) IN
        ring_carrier(laurent_field k)`
  ASSUME_TAC THENL
  [GEN_TAC THEN COND_CASES_TAC THEN
   ASM_SIMP_TAC[LAURENT_QEXPAND; LAURENT_COEFF_QTWIST; RING_POW;
                INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
   ALL_TAC] THEN
  SUBGOAL_THEN
   `(\i. if i = 0 then 0
         else SUC(if i - 1 < l then ((i - 1) + 1) MOD l else i - 1))
    permutes (0..l)`
  ASSUME_TAC THENL
  [MP_TAC(MATCH_MP PERMUTES_NUMSEG_SUC_LIFT (SPEC `l:num` PERMUTES_CYCLIC)) THEN
   REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC LAURENT_PHIPROD_COEFF_PERMUTES THEN
  EXISTS_TAC
   `\i. if i = 0 then 0
        else SUC(if i - 1 < l then ((i - 1) + 1) MOD l else i - 1)` THEN
  ASM_SIMP_TAC[ETA_AX; RING_HOMOMORPHISM_LAURENT_QTWIST] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_CASES_TAC `(i:num) = 0` THENL
  [ASM_REWRITE_TAC[] THEN
   ASM_SIMP_TAC[LAURENT_QTWIST_QEXPAND; GSYM RING_POW_POW; RING_POW_ONE;
                LAURENT_QTWIST_1];
   ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `b:num` SUBST_ALL_TAC o
    MATCH_MP (MESON[num_CASES] `~(i = 0) ==> ?b. i = SUC b`)) THEN
  SUBGOAL_THEN `(b:num) < l` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[NOT_SUC; SUC_SUB1] THEN
  ASM_SIMP_TAC[LAURENT_QTWIST_QTWIST; RING_POW;
               INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[GSYM(CONJUNCT2 ring_pow); ADD1] THEN
  ASM_CASES_TAC `(b:num) + 1 = l` THEN
  ASM_SIMP_TAC[MOD_REFL; MOD_LT; ring_pow;
               ARITH_RULE `(b:num) < l /\ ~(b + 1 = l) ==> b + 1 < l`]);;

(* ------------------------------------------------------------------------- *)
(* The same coefficients are fixed by the coefficient map of a ring          *)
(* endomorphism fixing the image of the rationals.                           *)
(* ------------------------------------------------------------------------- *)

let LAURENT_QSLOTS_PHIPROD_COEFF_COEFFMAP = prove
 (`!(k:A ring) (h:real->A) l c f g s n.
        field k /\ ring_homomorphism(rational_field,k) h /\ prime l /\
        c IN ring_carrier k /\ ring_order k c = l /\
        f IN ring_carrier(laurent_field rational_field) /\
        g IN ring_carrier(laurent_field rational_field) /\
        ring_homomorphism(k,k) s /\
        (!r. r IN ring_carrier rational_field ==> s(h r) = h r)
        ==> laurent_coeffmap (k,k) s
              (coeff n (laurent_phiprod k l
                (\i. if i = 0
                     then laurent_qexpand k l
                            (laurent_coeffmap (rational_field,k) h f)
                     else laurent_qtwist k (ring_pow k c (i - 1))
                            (laurent_coeffmap (rational_field,k) h g)))) =
            coeff n (laurent_phiprod k l
                (\i. if i = 0
                     then laurent_qexpand k l
                            (laurent_coeffmap (rational_field,k) h f)
                     else laurent_qtwist k (ring_pow k c (i - 1))
                            (laurent_coeffmap (rational_field,k) h g)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~((l:num) = 0)` ASSUME_TAC THENL
  [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `~(c:A = ring_0 k)` ASSUME_TAC THENL
  [DISCH_TAC THEN UNDISCH_TAC `ring_order k (c:A) = l` THEN
   ASM_SIMP_TAC[RING_ORDER_0; FIELD_IMP_NONTRIVIAL_RING]; ALL_TAC] THEN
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
  SUBGOAL_THEN
   `!i. (if i = 0
         then laurent_qexpand k l (laurent_coeffmap (rational_field,k) h f)
         else laurent_qtwist k (ring_pow k c (i - 1))
                (laurent_coeffmap (rational_field,k) (h:real->A) g)) IN
        ring_carrier(laurent_field k)`
  ASSUME_TAC THENL
  [GEN_TAC THEN COND_CASES_TAC THEN
   ASM_SIMP_TAC[LAURENT_QEXPAND; LAURENT_COEFF_QTWIST; RING_POW;
                INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
   ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:num`; `c:A`; `s:A->A`]
    RING_HOMOMORPHISM_PRIMROOT_PERMUTES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num->num` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC LAURENT_PHIPROD_COEFF_PERMUTES THEN
  EXISTS_TAC `\i. if i = 0 then 0 else SUC((e:num->num)(i - 1))` THEN
  ASM_SIMP_TAC[ETA_AX; RING_HOMOMORPHISM_LAURENT_COEFFMAP;
               PERMUTES_NUMSEG_SUC_LIFT] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_CASES_TAC `(i:num) = 0` THENL
  [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[LAURENT_COEFFMAP_QEXPAND];
   ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `b:num` SUBST_ALL_TAC o
    MATCH_MP (MESON[num_CASES] `~(i = 0) ==> ?b. i = SUC b`)) THEN
  SUBGOAL_THEN `(b:num) < l` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[NOT_SUC; SUC_SUB1] THEN
  ASM_SIMP_TAC[LAURENT_COEFFMAP_QTWIST; RING_POW;
               INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN]);;

(* ------------------------------------------------------------------------- *)
(* If the fixed elements of k are rational, every coefficient of the         *)
(* product polynomial of the slots is the coefficient map of the             *)
(* q-expansion of a rational Laurent series.                                 *)
(* ------------------------------------------------------------------------- *)

let LAURENT_QSLOTS_PHIPROD_DESCENDS = prove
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
                coeff n (laurent_phiprod k l
                  (\i. if i = 0
                       then laurent_qexpand k l
                              (laurent_coeffmap (rational_field,k) h f)
                       else laurent_qtwist k (ring_pow k c (i - 1))
                              (laurent_coeffmap (rational_field,k) h g))) =
                laurent_coeffmap (rational_field,k) h
                  (laurent_qexpand rational_field l e)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~((l:num) = 0)` ASSUME_TAC THENL
  [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  ABBREV_TAC
   `P = laurent_phiprod k l
         (\i. if i = 0
              then laurent_qexpand k l
                     (laurent_coeffmap (rational_field,k) (h:real->A) f)
              else laurent_qtwist k (ring_pow k c (i - 1))
                     (laurent_coeffmap (rational_field,k) h g))` THEN
  SUBGOAL_THEN `coeff n P IN ring_carrier(laurent_field (k:A ring))`
  ASSUME_TAC THENL
  [SUBGOAL_THEN `P IN ring_carrier(poly_ring (laurent_field (k:A ring)) (:1))`
   MP_TAC THENL
   [EXPAND_TAC "P" THEN REWRITE_TAC[LAURENT_PHIPROD; RING_PRODUCT];
    ALL_TAC] THEN
   REWRITE_TAC[POLY_RING; IN_ELIM_THM; ring_polynomial; ring_powerseries;
               coeff] THEN MESON_TAC[];
   ALL_TAC] THEN
  SUBGOAL_THEN `laurent_qtwist k c (coeff n P) = coeff n (P:(1->num)->
                 ((1->num)->A)#((1->num)->A)->bool)`
  ASSUME_TAC THENL
  [EXPAND_TAC "P" THEN MATCH_MP_TAC LAURENT_QSLOTS_PHIPROD_COEFF_QTWIST THEN
   ASM_REWRITE_TAC[];
   ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. ring_homomorphism(k,k) s /\
        (!r. r IN ring_carrier rational_field ==> s((h:real->A) r) = h r)
        ==> laurent_coeffmap (k,k) s (coeff n P) = coeff n P`
  ASSUME_TAC THENL
  [REPEAT STRIP_TAC THEN EXPAND_TAC "P" THEN
   MATCH_MP_TAC LAURENT_QSLOTS_PHIPROD_COEFF_COEFFMAP THEN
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
(* A ring homomorphism applied coefficientwise to X - a gives X - g(a).      *)
(* ------------------------------------------------------------------------- *)

let POLY_X_SUB_CONST_HOMOMORPHISM_COMPOSE = prove
 (`!(r:B ring) (r':C ring) (gg:B->C) a.
        ring_homomorphism(r,r') gg /\ a IN ring_carrier r
        ==> gg o poly_sub r (poly_var r one) (poly_const r a) =
            poly_sub r' (poly_var r' one) (poly_const r' (gg a))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; o_THM; poly_sub; poly_var; poly_const] THEN
  X_GEN_TAC `m:1->num` THEN
  W(MP_TAC o PART_MATCH (lhand o rand)
     (MATCH_MP RING_HOMOMORPHISM_SUB
       (ASSUME `ring_homomorphism(r:B ring,r':C ring) gg`)) o
     lhand o snd) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_0; RING_1];
    DISCH_THEN SUBST1_TAC] THEN
  BINOP_TAC THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1]);;

(* ------------------------------------------------------------------------- *)
(* A ring homomorphism maps the coefficients of a finite product of          *)
(* linear factors X - c(i) to those of the product of X - h(c(i)).           *)
(* ------------------------------------------------------------------------- *)

let POLY_PRODUCT_X_SUB_INDEXED_EXTEND = prove
 (`!(r:A ring) (r':B ring) (h:A->B) (k:C->bool) (c:C->A) n.
        ring_homomorphism(r,r') h /\ FINITE k /\
        (!i. i IN k ==> c i IN ring_carrier r)
        ==> h(coeff n (ring_product (poly_ring r (:1)) k
                        (\i. poly_sub r (poly_var r one)
                                        (poly_const r (c i))))) =
            coeff n (ring_product (poly_ring r' (:1)) k
                      (\i. poly_sub r' (poly_var r' one)
                                       (poly_const r' (h(c i)))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!p:(1->num)->A. (h:A->B)(coeff n p) = coeff n (h o p)`
   (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[coeff; o_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `r':B ring`; `h:A->B`; `(:1)`]
    RING_HOMOMORPHISM_POLY_RINGS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o ISPECL
   [`\i. poly_sub r (poly_var r one) (poly_const r ((c:C->A) i))`;
    `k:C->bool`] o BETA_RULE o MATCH_MP RING_HOMOMORPHISM_PRODUCT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[POLY_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV;
                 RING_POLYNOMIAL_SUB; RING_POLYNOMIAL_VAR;
                 RING_POLYNOMIAL_CONST];
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `i:C` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM] THEN
  MATCH_MP_TAC POLY_X_SUB_CONST_HOMOMORPHISM_COMPOSE THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* For a Gamma0(l)-invariant F, the coefficients of the polynomial with      *)
(* roots F at the l + 1 coset representatives are SL2(Z)-invariant.          *)
(* ------------------------------------------------------------------------- *)

let MODULAR_COSETPOLY_COEFF_SL2Z_INVARIANT = prove
 (`!l (F:complex->complex) A z n.
        prime l /\
        (!B w. B IN congruence_subgroup_0 l /\ w IN upper_halfplane
         ==> F(fractional_linear B w) = F w) /\
        A IN group_carrier modular_group /\ z IN upper_halfplane
        ==> coeff n (ring_product (poly_ring complex_ring (:1)) (0..l)
              (\i. poly_sub complex_ring (poly_var complex_ring one)
                     (poly_const complex_ring
                       (F(fractional_linear
                          (if i = 0 then ring_matrix_1 integer_ring
                                   else ring_matrix_mul integer_ring sl2_s
                                       (ring_mat2 (&1) (&(i - 1)) (&0) (&1)))
                                  (fractional_linear A z)))))) =
            coeff n (ring_product (poly_ring complex_ring (:1)) (0..l)
              (\i. poly_sub complex_ring (poly_var complex_ring one)
                     (poly_const complex_ring
                       (F(fractional_linear
                          (if i = 0 then ring_matrix_1 integer_ring
                                   else ring_matrix_mul integer_ring sl2_s
                                       (ring_mat2 (&1) (&(i - 1)) (&0) (&1)))
                                  z)))))`,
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
  FIRST_ASSUM(fun th ->
    GEN_REWRITE_TAC RAND_CONV [MATCH_MP RING_PRODUCT_PERMUTE th]) THEN
  MATCH_MP_TAC RING_PRODUCT_EQ THEN REWRITE_TAC[IN_NUMSEG; LE_0; o_THM] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  ABBREV_TAC
   `Rj = if i =
       0 then ring_matrix_1 integer_ring else ring_matrix_mul integer_ring
           sl2_s (ring_mat2 (&1) (&(i - 1)) (&0) (&1):mat2)` THEN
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
      (ring_matrix_mul integer_ring (ring_matrix_mul integer_ring (Rj:mat2) A)
       (mat2_adj Rk)) Rk =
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
  MATCH_MP_TAC FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `Rk IN group_carrier modular_group` THEN
  SIMP_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM; INT_LT_01]);;

(* ------------------------------------------------------------------------- *)
(* The embedded coefficients of the descended slot polynomial realize        *)
(* the coefficients of the coset polynomial of F at height 1.                *)
(* ------------------------------------------------------------------------- *)

let MODULAR_QSLOTS_HASSUM_COSETPOLY_COEFF = prove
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
        coeff n (laurent_phiprod k l
                  (\i. if i = 0
                       then laurent_qexpand k l
                              (laurent_coeffmap (rational_field,k) h f)
                       else laurent_qtwist k (ring_pow k c (i - 1))
                              (laurent_coeffmap (rational_field,k) h g))) =
        laurent_coeffmap (rational_field,k) h
          (laurent_qexpand rational_field l e) /\
        z IN upper_halfplane
        ==> ((\m:int. Cx(laurent_coeff rational_field m e) *
                      nome (&1) (Cx(real_of_int m) * z))
             family_sums
                 (coeff n (ring_product (poly_ring complex_ring (:1)) (0..l)
                         (\i. poly_sub complex_ring (poly_var complex_ring one)
                                (poly_const complex_ring
                                  (FF(fractional_linear
                                      (if i = 0 then ring_matrix_1 integer_ring
                                              else ring_matrix_mul integer_ring
                                                  sl2_s
                                                     (ring_mat2 (&1) (&(i - 1))
                                                         (&0) (&1)))
                                             z))))))) (:int)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  MP_TAC FIELD_COMPLEX_RING THEN DISCH_TAC THEN
  MP_TAC FIELD_RATIONAL_FIELD THEN DISCH_TAC THEN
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
  SUBGOAL_THEN
   `!w. w IN upper_halfplane
        ==> ((\m:int. laurent_coeff complex_ring m
                        (laurent_qexpand complex_ring l
                          (laurent_coeffmap (k,complex_ring) (sg:A->complex)
                            (laurent_coeffmap (rational_field,k) (h:real->A)
                               e))) *
                      nome (&l) (Cx(real_of_int m) * w))
             family_sums
                 (coeff n (ring_product (poly_ring complex_ring (:1)) (0..l)
                         (\i. poly_sub complex_ring (poly_var complex_ring one)
                                (poly_const complex_ring
                                  (FF(fractional_linear ((R:num->mat2) i)
                                      w)))))))
                                      (:int)`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`&l:real`; `0..l`;
      `\i:num. laurent_coeffmap (k,complex_ring) (sg:A->complex)
               ((SL:num->((1->num)->A)#((1->num)->A)->bool) i)`;
      `\i w. (FF:complex->complex)(fractional_linear ((R:num->mat2) i) w)`]
     HASSUM_QPARAM_POLY_COEFF_PRODUCT) THEN
    REWRITE_TAC[FINITE_NUMSEG] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[REAL_OF_NUM_LT; LE_1; LAURENT_COEFFMAP];
      DISCH_THEN(MP_TAC o SPECL [`n:num`; `w:complex`]) THEN
      ASM_REWRITE_TAC[]] THEN
    MP_TAC(ISPECL
     [`laurent_field (k:A ring)`; `laurent_field complex_ring`;
      `laurent_coeffmap (k,complex_ring) (sg:A->complex)`; `0..l`;
      `SL:num->((1->num)->A)#((1->num)->A)->bool`; `n:num`]
     POLY_PRODUCT_X_SUB_INDEXED_EXTEND) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_COEFFMAP; FINITE_NUMSEG] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[GSYM LAURENT_PHIPROD] THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `laurent_coeffmap (k,complex_ring) (sg:A->complex)
        (laurent_coeffmap (rational_field,k) (h:real->A)
          (laurent_qexpand rational_field l e)) =
      laurent_qexpand complex_ring l
        (laurent_coeffmap (k,complex_ring) sg
          (laurent_coeffmap (rational_field,k) h e))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[LAURENT_COEFFMAP_QEXPAND; LAURENT_COEFFMAP];
      REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:num`;
    `laurent_coeffmap (k,complex_ring) (sg:A->complex)
       (laurent_coeffmap (rational_field,k) (h:real->A) e)`;
    `\w. coeff n (ring_product (poly_ring complex_ring (:1)) (0..l)
           (\i. poly_sub complex_ring (poly_var complex_ring one)
                  (poly_const complex_ring
                    (FF(fractional_linear ((R:num->mat2) i) w)))))`]
   HASSUM_QPARAM_QEXPAND) THEN
  ASM_SIMP_TAC[LAURENT_COEFFMAP; LAURENT_COEFF_IN_CARRIER] THEN
  DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Integrality of f over Q[jq] from the data of a field k with a             *)
(* primitive l-th root of unity c, whose fixed elements are rational,        *)
(* and an embedding of k into the complex numbers.                           *)
(* ------------------------------------------------------------------------- *)

let ISINTEGRAL_ADJOIN_JQ_OF_DATA = prove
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
        ==> integral_element
              (subring_generated (laurent_field rational_field)
                 (modular_jq rational_field INSERT
                  IMAGE (laurent_const rational_field)
                        (ring_carrier rational_field)),
               laurent_field rational_field) I f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  MP_TAC FIELD_RATIONAL_FIELD THEN DISCH_TAC THEN
  MP_TAC(GEN `n:num` (ISPECL
   [`k:A ring`; `h:real->A`; `l:num`; `c:A`;
    `f:((1->num)->real)#((1->num)->real)->bool`;
    `g:((1->num)->real)#((1->num)->real)->bool`; `n:num`]
   LAURENT_QSLOTS_PHIPROD_DESCENDS)) THEN
  ASM_REWRITE_TAC[SKOLEM_THM; FORALL_AND_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num->((1->num)->real)#((1->num)->real)->bool`
    STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!n:num. (e:num->((1->num)->real)#((1->num)->real)->bool) n IN
            ring_carrier
              (subring_generated (laurent_field rational_field)
                 (modular_jq rational_field INSERT
                  IMAGE (laurent_const rational_field)
                        (ring_carrier rational_field)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `n:num` THEN
    MATCH_MP_TAC MEM_ADJOIN_JQ_OF_HASSUM_OF_SLASH_INVARIANT THEN
    EXISTS_TAC
     `\w. coeff n (ring_product (poly_ring complex_ring (:1)) (0..l)
            (\i. poly_sub complex_ring (poly_var complex_ring one)
                   (poly_const complex_ring
                     ((FF:complex->complex)
                       (fractional_linear
                        (if i = 0 then ring_matrix_1 integer_ring
                                 else ring_matrix_mul integer_ring sl2_s
                                     (ring_mat2 (&1) (&(i - 1)) (&0)
                                      (&1):mat2))
                                w)))))` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
      MATCH_MP_TAC MODULAR_QSLOTS_HASSUM_COSETPOLY_COEFF THEN
      MAP_EVERY EXISTS_TAC
       [`k:A ring`; `h:real->A`; `sg:A->complex`; `c:A`;
        `f:((1->num)->real)#((1->num)->real)->bool`;
        `g:((1->num)->real)#((1->num)->real)->bool`] THEN
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN
      MATCH_MP_TAC MODULAR_COSETPOLY_COEFF_SL2Z_INVARIANT THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. (if i = 0
         then laurent_qexpand k l (laurent_coeffmap (rational_field,k) h f)
         else laurent_qtwist k (ring_pow k c (i - 1))
                (laurent_coeffmap (rational_field,k) (h:real->A) g)) IN
        ring_carrier(laurent_field k)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `~(c = ring_0 (k:A ring))` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `ring_order k (c:A) = l` THEN
      ASM_SIMP_TAC[RING_ORDER_0; FIELD_IMP_NONTRIVIAL_RING]; ALL_TAC] THEN
    GEN_TAC THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[LAURENT_QEXPAND; LAURENT_COEFF_QTWIST; RING_POW;
                 INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                 LAURENT_COEFFMAP];
    ALL_TAC] THEN
  ABBREV_TAC
   `P = laurent_phiprod k l
         (\i. if i = 0
              then laurent_qexpand k l
                     (laurent_coeffmap (rational_field,k) (h:real->A) f)
              else laurent_qtwist k (ring_pow k c (i - 1))
                     (laurent_coeffmap (rational_field,k) h g))` THEN
  SUBGOAL_THEN
   `(P:(1->num)->((1->num)->A)#((1->num)->A)->bool) IN
    ring_carrier(poly_ring (laurent_field k) (:1))`
  ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN REWRITE_TAC[LAURENT_PHIPROD; RING_PRODUCT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `monic (laurent_field k) (P:(1->num)->((1->num)->A)#((1->num)->A)->bool) /\
    poly_deg (laurent_field k) P = l + 1`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN
    ASM_SIMP_TAC[MONIC_LAURENT_PHIPROD; POLY_DEG_LAURENT_PHIPROD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_eval (laurent_field k)
      (P:(1->num)->((1->num)->A)#((1->num)->A)->bool)
      (laurent_qexpand k l (laurent_coeffmap (rational_field,k) h f)) =
    ring_0 (laurent_field k)`
  ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN
    MP_TAC(ISPECL [`k:A ring`; `l:num`;
      `\i. if i = 0
           then laurent_qexpand k l
                  (laurent_coeffmap (rational_field,k) (h:real->A) f)
           else laurent_qtwist k (ring_pow k c (i - 1))
                  (laurent_coeffmap (rational_field,k) h g)`; `0`]
      POLY_EVAL_LAURENT_PHIPROD_CONJ) THEN
    ASM_REWRITE_TAC[LE_0];
    ALL_TAC] THEN
  ABBREV_TAC
   `io = \x. laurent_coeffmap (rational_field,k) (h:real->A)
               (laurent_qexpand rational_field l x)` THEN
  SUBGOAL_THEN
   `ring_homomorphism(laurent_field rational_field,laurent_field k)
                     (io:(((1->num)->real)#((1->num)->real)->bool)->
                         (((1->num)->A)#((1->num)->A)->bool))`
  (LABEL_TAC "hio") THENL
   [SUBGOAL_THEN `io = laurent_coeffmap (rational_field,k) (h:real->A) o
                       laurent_qexpand rational_field l`
    SUBST1_TAC THENL
     [EXPAND_TAC "io" THEN REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `laurent_field rational_field` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND;
                 RING_HOMOMORPHISM_LAURENT_COEFFMAP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN ring_carrier(laurent_field rational_field) /\
          y IN ring_carrier(laurent_field rational_field) /\
          (io:(((1->num)->real)#((1->num)->real)->bool)->
              (((1->num)->A)#((1->num)->A)->bool)) x = io y
          ==> x = y`
  (LABEL_TAC "inj") THENL
   [EXPAND_TAC "io" THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC LAURENT_QEXPAND_INJECTIVE THEN
    MAP_EVERY EXISTS_TAC [`rational_field`; `l:num`] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`rational_field`; `k:A ring`; `h:real->A`]
      LAURENT_COEFFMAP_INJECTIVE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[LAURENT_QEXPAND];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. coeff n P = (io:(((1->num)->real)#((1->num)->real)->bool)->
                   (((1->num)->A)#((1->num)->A)->bool)) (e n)`
  (LABEL_TAC "co") THENL
   [EXPAND_TAC "io" THEN EXPAND_TAC "P" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(io:(((1->num)->real)#((1->num)->real)->bool)->
        (((1->num)->A)#((1->num)->A)->bool)) f =
    laurent_qexpand k l (laurent_coeffmap (rational_field,k) h f)`
  ASSUME_TAC THENL
   [EXPAND_TAC "io" THEN ASM_SIMP_TAC[LAURENT_COEFFMAP_QEXPAND]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(io:(((1->num)->real)#((1->num)->real)->bool)->
        (((1->num)->A)#((1->num)->A)->bool))
      (ring_1 (laurent_field rational_field)) = ring_1 (laurent_field k) /\
    io (ring_0 (laurent_field rational_field)) = ring_0 (laurent_field k)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_1; MATCH_MP_TAC RING_HOMOMORPHISM_0] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subring_generated (laurent_field rational_field)
       (modular_jq rational_field INSERT
        IMAGE (laurent_const rational_field) (ring_carrier rational_field))`;
    `laurent_field rational_field`;
    `I:(((1->num)->real)#((1->num)->real)->bool)->
       (((1->num)->real)#((1->num)->real)->bool)`;
    `f:((1->num)->real)#((1->num)->real)->bool`] INTEGRAL_ELEMENT_ALT) THEN
  REWRITE_TAC[REWRITE_RULE[GSYM I_DEF] RING_HOMOMORPHISM_INCLUSION] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[I_THM] THEN
  EXISTS_TAC `l + 1` THEN
  EXISTS_TAC `e:num->((1->num)->real)#((1->num)->real)->bool` THEN
  ASM_REWRITE_TAC[SUBRING_GENERATED] THEN CONJ_TAC THEN
  USE_THEN "inj" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_1; RING_SUM] THENL
   [USE_THEN "co" (fun th -> REWRITE_TAC[GSYM th]) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `monic (laurent_field (k:A ring))
            (P:(1->num)->((1->num)->A)#((1->num)->A)->bool)` THEN
    ASM_REWRITE_TAC[monic];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_0; RING_0] THEN
  FIRST_ASSUM(fun th -> W(MP_TAC o PART_MATCH (lhand o rand)
    (MATCH_MP RING_HOMOMORPHISM_SUM th) o lhand o snd)) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG; RING_MUL; RING_POW] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[o_DEF] THEN
  USE_THEN "hio" (fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
    MATCH_MP RING_HOMOMORPHISM_POW th; RING_POW]) THEN
  USE_THEN "co" (fun th -> REWRITE_TAC[GSYM th]) THEN
  MP_TAC(ISPECL
   [`laurent_field (k:A ring)`;
    `laurent_qexpand k l (laurent_coeffmap (rational_field,k) (h:real->A) f)`;
    `P:(1->num)->((1->num)->A)#((1->num)->A)->bool`] POLY_EVAL_EXPAND) THEN
  ASM_SIMP_TAC[LAURENT_QEXPAND; LAURENT_COEFFMAP] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The inclusion of the rationals into any subfield of the complex           *)
(* numbers is a ring homomorphism.                                           *)
(* ------------------------------------------------------------------------- *)

let RING_HOMOMORPHISM_RATIONAL_SUBFIELD_GENERATED_CX = prove
 (`!s. ring_homomorphism(rational_field,subfield_generated complex_ring s) Cx`,
  GEN_TAC THEN
  SIMP_TAC[ring_homomorphism; RATIONAL_FIELD_CLAUSES; SUBSET; FORALL_IN_IMAGE;
           IN_ELIM_THM; CONJUNCT2 SUBFIELD_GENERATED; COMPLEX_RING_CLAUSES;
           CX_NEG; CX_ADD; CX_MUL; G0R_RATIONAL_IN_SUBFIELD]);;

(* ------------------------------------------------------------------------- *)
(* An element of the cyclotomic field Q(zeta_N) fixed by every ring          *)
(* automorphism fixing the rationals is rational.                            *)
(* ------------------------------------------------------------------------- *)

let CYCLOTOMIC_SUBFIELD_FIXED_RATIONAL = prove
 (`!N x. ~(N = 0) /\
         x IN ring_carrier(subfield_generated complex_ring
                             {cexp(Cx(&2) * Cx pi * ii / Cx(&N))}) /\
         (!s. ring_automorphism
                (subfield_generated complex_ring
                   {cexp(Cx(&2) * Cx pi * ii / Cx(&N))}) s /\
              (!r. r IN ring_carrier rational_field ==> s(Cx r) = Cx r)
              ==> s x = x)
         ==> ?r. r IN ring_carrier rational_field /\ Cx r = x`,
  INTRO_TAC "!N x; nz xk fix" THEN
  MP_TAC(SPECL [`N:num`; `x:complex`] G0R_FIXED_RATIONAL) THEN
  ASM_REWRITE_TAC[RATIONAL_FIELD_CLAUSES; IN_ELIM_THM] THEN
  ANTS_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
  X_GEN_TAC `sg:complex->complex` THEN
  REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM; I_THM] THEN
  INTRO_TAC "perm aut fixq" THEN
  USE_THEN "fix" MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[RATIONAL_FIELD_CLAUSES; IN_ELIM_THM] THEN
  X_GEN_TAC `r:real` THEN DISCH_TAC THEN
  USE_THEN "fixq" MATCH_MP_TAC THEN
  SIMP_TAC[SUBFIELD_GENERATED_IDEMPOT_GEN; SING_SUBSET; EMPTY_SUBSET;
           RING_0] THEN
  ASM_SIMP_TAC[G0R_RATIONAL_IN_SUBFIELD]);;

(* ------------------------------------------------------------------------- *)
(* If F is Gamma0(l)-invariant on the upper half plane for a prime l,        *)
(* with q-expansions f at the cusp infinity and g (in q^(1/l)) at the        *)
(* cusp 0, then f is integral over Q[jq].                                    *)
(* ------------------------------------------------------------------------- *)

let ISINTEGRAL_ADJOIN_JQ_OF_HASSUM_OF_GAMMA0_INVARIANT = prove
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
        ==> integral_element
              (subring_generated (laurent_field rational_field)
                 (modular_jq rational_field INSERT
                  IMAGE (laurent_const rational_field)
                        (ring_carrier rational_field)),
               laurent_field rational_field) I f`,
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
    `FF:complex->complex`] ISINTEGRAL_ADJOIN_JQ_OF_DATA) THEN
  ASM_SIMP_TAC[I_THM; RING_HOMOMORPHISM_RATIONAL_SUBFIELD_GENERATED_CX;
               RING_HOMOMORPHISM_SUBFIELD_INCLUSION;
               NUMBER_FIELD_IMP_FIELD] THEN
  X_GEN_TAC `x:complex` THEN STRIP_TAC THEN
  MATCH_MP_TAC CYCLOTOMIC_SUBFIELD_FIXED_RATIONAL THEN
  EXISTS_TAC `l:num` THEN ASM_REWRITE_TAC[]);;

the_interface := modcurve_jqintegral_saved_interface;;
