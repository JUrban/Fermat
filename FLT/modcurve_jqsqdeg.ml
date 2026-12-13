(* -------------------------------------------------------------------------- *)
(* Degrees and non-membership for the q-expansions of j adjoined to subfields *)
(* of Q((q)): Mazur's prime and square steps.                                *)
(* Main statements: FINRANK_ADJOIN_JQN_PRIME_OF_NOT_MEM,                     *)
(* FINRANK_ADJOIN_JQN_SQ_OF_NOT_MEM, JQN_PRIME_NOT_MEM_ADJOIN,               *)
(* JQN_SQ_NOT_MEM_ADJOIN.                                                    *)
(* General lemma: ROOT_OF_UNITY_RATIONAL_AUTOMORPHISM_EXISTS; helpers         *)
(* JQN_SQ_SLOT_POLY_FACTOR and JQN_PRIME_MINPOLY_OF_NOT_MEM.                  *)
(* -------------------------------------------------------------------------- *)
(* Pruned for this repository: 2 of the 7 theorems of this file are kept.    *)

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
needs "100/perfect.ml";;
needs "100/sqrt.ml";;
needs "Multivariate/lpspaces.ml";;
needs "100/fourier.ml";;
needs "FLT/modcurve_fullsq.ml";;
needs "FLT/modcurve_jqprimeadjoin.ml";;
needs "FLT/modcurve_eqfulldeg.ml";;
needs "FLT/modcurve_phiroot.ml";;

let modcurve_jqsqdeg_saved_interface = !the_interface;;
prioritize_num();;

(* For n <> 0 and c coprime to n there is a number field K with an element
   z of order n and a ring endomorphism of K fixing the rationals and
   sending z to z^c (general; the prime-subfield lemma is a local copy of
   RATIONAL_FIELD_HOMOMORPHISM_INTO_PRIME_SUBFIELD, FLT/mf_constredgauss.ml).
       *)
let ROOT_OF_UNITY_RATIONAL_AUTOMORPHISM_EXISTS =
  let RATIONAL_FIELD_HOMOMORPHISM_INTO_PRIME_SUBFIELD = prove
 (`!(k:A ring) h x.
        field k /\ ring_char k = 0 /\ ring_homomorphism(rational_field,k) h /\
        rational x
        ==> h x IN ring_carrier(subfield_generated k {})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[PRIME_SUBFIELD_CHAR_0; IN_ELIM_THM] THEN
  UNDISCH_TAC `rational x` THEN REWRITE_TAC[RATIONAL_INT_FRAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:int` (X_CHOOSE_THEN `b:int`
    STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`a:int`; `b:int`] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_unit rational_field (ring_of_int rational_field b)`
  ASSUME_TAC THENL
   [SIMP_TAC[FIELD_UNIT; FIELD_RATIONAL_FIELD; RING_OF_INT] THEN
    REWRITE_TAC[RATIONAL_FIELD_OF_INT; RATIONAL_FIELD_CLAUSES] THEN
    ASM_MESON_TAC[REAL_OF_INT_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `real_of_int a / real_of_int b =
    ring_mul rational_field (ring_of_int rational_field a)
      (ring_inv rational_field (ring_of_int rational_field b))`
  SUBST1_TAC THENL
   [SIMP_TAC[RATIONAL_FIELD_OF_INT; RATIONAL_FIELD_OPS; RATIONAL_REAL_OF_INT;
             RATIONAL_FIELD_CLAUSES; real_div];
    ALL_TAC] THEN
  REWRITE_TAC[ring_div] THEN
  FIRST_ASSUM(fun th ->
    W(MP_TAC o PART_MATCH (lhand o rand) (MATCH_MP RING_HOMOMORPHISM_MUL th) o
      lhand o snd)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[RING_OF_INT] THEN MATCH_MP_TAC RING_INV THEN
    ASM_REWRITE_TAC[RING_OF_INT];
    DISCH_THEN SUBST1_TAC] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_INV th]) THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th])) in
  prove
 (`!n c. ~(n = 0) /\ coprime(c,n)
         ==> ?(K:(real#num)ring) (e:real->real#num) z sg.
               number_field K /\ ring_homomorphism(rational_field,K) e /\
               z IN ring_carrier K /\ ring_order K z = n /\
               ring_homomorphism(K,K) sg /\
               (!x. x IN ring_carrier rational_field ==> sg(e x) = e x) /\
               sg z = ring_pow K z c`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_char rational_field = 0` ASSUME_TAC THENL
   [REWRITE_TAC[RING_CHAR_EQ_0; RATIONAL_FIELD_OPS; RATIONAL_FIELD_CLAUSES;
                REAL_OF_NUM_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rational_field`; `n:num`]
    FIELD_EXTENSION_ROOT_OF_UNITY_EXISTS) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; DIVIDES_ZERO] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`l:(real#num)ring`; `h:real->real#num`; `w:real#num`] THEN
  STRIP_TAC THEN
  ABBREV_TAC
   `K0 = subring_generated l
           ((w:real#num) INSERT IMAGE h (ring_carrier rational_field))` THEN
  SUBGOAL_THEN `finite_extension(rational_field,K0) (h:real->real#num)`
  ASSUME_TAC THENL
   [EXPAND_TAC "K0" THEN MATCH_MP_TAC FINITE_SIMPLE_ALGEBRAIC_EXTENSION THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`h:real->real#num`; `rational_field`; `l:(real#num)ring`;
                   `w:real#num`; `n:num`] ALGEBRAIC_OVER_POW_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN `ring_pow l (w:real#num) n = ring_1 l` SUBST1_TAC THENL
     [ASM_MESON_TAC[RING_ORDER_DIVIDES; DIVIDES_REFL]; ALL_TAC] THEN
    ASM_SIMP_TAC[ALGEBRAIC_OVER_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `number_field(K0:(real#num)ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[NUMBER_FIELD_FINITE_EXTENSION;
                  NUMBER_FIELD_RATIONAL_FIELD_COMPAT];
    ALL_TAC] THEN
  SUBGOAL_THEN `(w:real#num) IN ring_carrier K0 /\ ring_order K0 w = n /\
                field (K0:(real#num)ring) /\
                ring_homomorphism(rational_field,K0) (h:real->real#num)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `(w:real#num) IN ring_carrier K0` ASSUME_TAC THENL
     [EXPAND_TAC "K0" THEN MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
      ASM_REWRITE_TAC[IN_INSERT];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `finite_extension(rational_field,K0) (h:real->real#num)` THEN
    REWRITE_TAC[finite_extension; field_extension] THEN
    SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN DISCH_TAC THEN
    EXPAND_TAC "K0" THEN ASM_MESON_TAC[RING_ORDER_SUBRING_GENERATED];
    ALL_TAC] THEN
  ABBREV_TAC
   `K = subfield_generated K0
          ((w:real#num) INSERT IMAGE h (ring_carrier rational_field))` THEN
  SUBGOAL_THEN
   `number_field(K:(real#num)ring) /\ field K /\ ring_char K = 0 /\
    (w:real#num) IN ring_carrier K /\ ring_order K w = n /\
    (!x. x IN ring_carrier rational_field
         ==> (h:real->real#num) x IN ring_carrier K)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `number_field(K:(real#num)ring)` ASSUME_TAC THENL
     [EXPAND_TAC "K" THEN ASM_SIMP_TAC[NUMBER_FIELD_SUBFIELD_GENERATED];
      ALL_TAC] THEN
    SUBGOAL_THEN `(w:real#num) IN ring_carrier K` ASSUME_TAC THENL
     [EXPAND_TAC "K" THEN MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
      ASM_REWRITE_TAC[IN_INSERT];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [EXPAND_TAC "K" THEN ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED];
      ASM_MESON_TAC[number_field];
      EXPAND_TAC "K" THEN ASM_MESON_TAC[RING_ORDER_SUBFIELD_GENERATED];
      X_GEN_TAC `x:real` THEN DISCH_TAC THEN EXPAND_TAC "K" THEN
      MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
      REWRITE_TAC[IN_INSERT; IN_IMAGE] THEN
      CONJ_TAC THENL [ALL_TAC; ASM_MESON_TAC[]] THEN
      UNDISCH_TAC `ring_homomorphism(rational_field,K0) (h:real->real#num)` THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(rational_field,K) (h:real->real#num)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `K = subring_generated K0 (ring_carrier(K:(real#num)ring))`
    SUBST1_TAC THENL
     [EXPAND_TAC "K" THEN REWRITE_TAC[SUBRING_GENERATED_BY_SUBFIELD_GENERATED];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_HOMOMORPHISM_INTO_SUBRING_EQ o
      snd) THEN
    ANTS_TAC THENL
     [EXPAND_TAC "K" THEN
      ASM_MESON_TAC[SUBFIELD_SUBFIELD_GENERATED; subfield_of];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier rational_field
        ==> (h:real->real#num) x IN
            ring_carrier(subfield_generated K {})`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RATIONAL_FIELD_HOMOMORPHISM_INTO_PRIME_SUBFIELD THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `x IN ring_carrier rational_field` THEN
    REWRITE_TAC[RATIONAL_FIELD_CLAUSES; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `subfield_generated K {w:real#num} = K` ASSUME_TAC THENL
   [REWRITE_TAC[SUBFIELD_GENERATED_EQ; GSYM SUBSET_ANTISYM_EQ] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET]; ALL_TAC] THEN
    MP_TAC(ISPECL [`K0:(real#num)ring`;
      `(w:real#num) INSERT IMAGE h (ring_carrier rational_field)`]
      SUBFIELD_GENERATED_IDEMPOT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
    ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED] THEN
    REWRITE_TAC[INSERT_SUBSET; SUBSET; FORALL_IN_IMAGE] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN ASM_REWRITE_TAC[IN_SING;
                                                                  NOT_IN_EMPTY];
      ALL_TAC] THEN
    X_GEN_TAC `x:real` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_carrier(subfield_generated K {}) SUBSET
      ring_carrier(subfield_generated K {w:real#num})`
    MP_TAC THENL
     [MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
      ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED; SING_SUBSET; EMPTY_SUBSET] THEN
      MESON_TAC[RING_0; SUBFIELD_GENERATED];
      ASM SET_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`K:(real#num)ring`; `w:real#num`; `n:num`; `c:num`]
    CYCLOTOMIC_FIELD_GALOIS_GROUP_EXISTS) THEN
  ASM_REWRITE_TAC[IN_GALOIS_GROUP; I_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `sg:real#num->real#num` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC
   [`K:(real#num)ring`; `h:real->real#num`; `w:real#num`;
    `sg:real#num->real#num`] THEN
  ASM_SIMP_TAC[] THEN
  ASM_MESON_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM]);;

(* The prime step behind the degree theorem below, with the modular data
   c, m of Phi_p given: j(q^p) is algebraic over the subfield s, its
   minimal polynomial is Phi_p(X,j) (the slice at j), separable, of
   degree p + 1, and so is the degree of the adjunction (local copy of
   the prime-subfield lemma as above). *)
let JQN_PRIME_MINPOLY_OF_NOT_MEM =
  let RATIONAL_FIELD_HOMOMORPHISM_INTO_PRIME_SUBFIELD = prove
 (`!(k:A ring) h x.
        field k /\ ring_char k = 0 /\ ring_homomorphism(rational_field,k) h /\
        rational x
        ==> h x IN ring_carrier(subfield_generated k {})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[PRIME_SUBFIELD_CHAR_0; IN_ELIM_THM] THEN
  UNDISCH_TAC `rational x` THEN REWRITE_TAC[RATIONAL_INT_FRAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:int` (X_CHOOSE_THEN `b:int`
    STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`a:int`; `b:int`] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_unit rational_field (ring_of_int rational_field b)`
  ASSUME_TAC THENL
   [SIMP_TAC[FIELD_UNIT; FIELD_RATIONAL_FIELD; RING_OF_INT] THEN
    REWRITE_TAC[RATIONAL_FIELD_OF_INT; RATIONAL_FIELD_CLAUSES] THEN
    ASM_MESON_TAC[REAL_OF_INT_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `real_of_int a / real_of_int b =
    ring_mul rational_field (ring_of_int rational_field a)
      (ring_inv rational_field (ring_of_int rational_field b))`
  SUBST1_TAC THENL
   [SIMP_TAC[RATIONAL_FIELD_OF_INT; RATIONAL_FIELD_OPS; RATIONAL_REAL_OF_INT;
             RATIONAL_FIELD_CLAUSES; real_div];
    ALL_TAC] THEN
  REWRITE_TAC[ring_div] THEN
  FIRST_ASSUM(fun th ->
    W(MP_TAC o PART_MATCH (lhand o rand) (MATCH_MP RING_HOMOMORPHISM_MUL th) o
      lhand o snd)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[RING_OF_INT] THEN MATCH_MP_TAC RING_INV THEN
    ASM_REWRITE_TAC[RING_OF_INT];
    DISCH_THEN SUBST1_TAC] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_INV th]) THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th])) in
  prove
 (`!s p (c:num->num->int) m.
     s subfield_of laurent_field rational_field /\
     modular_jq rational_field IN s /\ prime p /\
     ~(laurent_qexpand rational_field p (modular_jq rational_field) IN s) /\
     (!a b. m < a \/ m < b ==> c a b = &0) /\
     (!b. c (dedekind_psi p) b = if b = 0 then &1 else &0) /\
     (!a b. dedekind_psi p < a ==> c a b = &0) /\
     laurent_zpoly2 rational_field c m (modular_jq rational_field)
      (laurent_qexpand rational_field p (modular_jq rational_field)) =
     ring_0 (laurent_field rational_field) /\
     (!x y. x IN ring_carrier(laurent_field rational_field) /\
            y IN ring_carrier(laurent_field rational_field)
            ==> laurent_zpoly2 rational_field c m x y =
                laurent_zpoly2 rational_field c m y x)
     ==> algebraic_over
          (subfield_generated (laurent_field rational_field) s,
           laurent_field rational_field) I
          (laurent_qexpand rational_field p (modular_jq rational_field)) /\
         minimal_polynomial
          (subfield_generated (laurent_field rational_field) s,
           laurent_field rational_field) I
          (laurent_qexpand rational_field p (modular_jq rational_field)) =
         (\v:1->num. ring_sum (laurent_field rational_field) (0..m)
           (\b. ring_mul (laurent_field rational_field)
                 (laurent_const rational_field
                   (ring_of_int rational_field (c (v one) b)))
                 (ring_pow (laurent_field rational_field)
                   (modular_jq rational_field) b))) /\
         poly_separable (subfield_generated (laurent_field rational_field) s)
          (minimal_polynomial
            (subfield_generated (laurent_field rational_field) s,
             laurent_field rational_field) I
            (laurent_qexpand rational_field p (modular_jq rational_field))) /\
         poly_deg (subfield_generated (laurent_field rational_field) s)
          (minimal_polynomial
            (subfield_generated (laurent_field rational_field) s,
             laurent_field rational_field) I
            (laurent_qexpand rational_field p (modular_jq rational_field))) =
         p + 1 /\
         extension_degree
          (subfield_generated (laurent_field rational_field) s,
           subfield_generated (laurent_field rational_field)
            (laurent_qexpand rational_field p (modular_jq rational_field)
             INSERT s)) I = p + 1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `rational_field` LAURENT_FIELD) THEN
  MP_TAC(ISPEC `rational_field` MODULAR_JQ) THEN
  REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1)
      THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  SUBGOAL_THEN
   `laurent_qexpand rational_field (p * p) (modular_jq rational_field) IN
    ring_carrier(laurent_field rational_field) /\
    laurent_qexpand rational_field p (modular_jq rational_field) IN
    ring_carrier(laurent_field rational_field)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[LAURENT_QEXPAND; FIELD_RATIONAL_FIELD; MULT_EQ_0]; ALL_TAC]
       THEN
  SUBGOAL_THEN `(s:(((1->num)->real)#((1->num)->real)->bool)->bool) SUBSET
      ring_carrier(laurent_field rational_field)`
  ASSUME_TAC THENL [ASM_SMT_TAC[subfield_of; subring_of]; ALL_TAC] THEN
  SUBGOAL_THEN `dedekind_psi p = p + 1` ASSUME_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_PSI_PRIME]; ALL_TAC] THEN
  SUBGOAL_THEN `dedekind_psi p <= m` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
    UNDISCH_TAC
     `!b. (c:num->num->int) (dedekind_psi p) b = if b = 0 then &1 else &0` THEN
    DISCH_THEN(MP_TAC o SPEC `0`) THEN ASM_SIMP_TAC[INT_OF_NUM_EQ; ARITH_EQ];
    ALL_TAC] THEN
  ABBREV_TAC `kf = subfield_generated (laurent_field rational_field)
                    (s:(((1->num)->real)#((1->num)->real)->bool)->bool)` THEN
  SUBGOAL_THEN
   `field (kf:(((1->num)->real)#((1->num)->real)->bool) ring) /\
    ring_homomorphism(kf,laurent_field rational_field) (I:(((1->num)->real)#
        ((1->num)->real)->bool)->(((1->num)->real)#((1->num)->real)->bool))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "kf" THEN CONJ_TAC THENL
     [MATCH_MP_TAC FIELD_SUBFIELD_GENERATED THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBFIELD_GENERATED THEN
      REWRITE_TAC[RING_HOMOMORPHISM_I]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier kf = (s:(((1->num)->real)#((1->num)->real)->bool)->
      bool)` ASSUME_TAC THENL
   [EXPAND_TAC "kf" THEN MATCH_MP_TAC CARRIER_SUBFIELD_GENERATED_SUBFIELD THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension(kf,laurent_field rational_field) (I:(((1->num)->real)#((1->
       num)->real)->bool)->(((1->num)->real)#((1->num)->real)->bool))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[field_extension] THEN
    MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (laurent_const rational_field) (ring_carrier rational_field) SUBSET
    ring_carrier kf`
  ASSUME_TAC THENL
   [MP_TAC(MATCH_MP LAURENT_CONST FIELD_RATIONAL_FIELD) THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_char(laurent_field rational_field) = 0` ASSUME_TAC THENL
     [MATCH_MP_TAC(INST_TYPE [`:real`,`:A`] RING_CHAR_EQ_0_FIELD_HOMOMORPHISM)
         THEN
      MAP_EVERY EXISTS_TAC [`rational_field`; `laurent_const rational_field`]
          THEN
      ASM_SIMP_TAC[FIELD_RATIONAL_FIELD; FIELD_IMP_NONTRIVIAL_RING] THEN
      REWRITE_TAC[RING_CHAR_EQ_0; RATIONAL_FIELD_OPS;
                  RATIONAL_FIELD_CLAUSES; REAL_OF_NUM_EQ];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `r:real` THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`laurent_field rational_field`;
                   `laurent_const rational_field`; `r:real`]
      RATIONAL_FIELD_HOMOMORPHISM_INTO_PRIME_SUBFIELD) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `r IN ring_carrier rational_field` THEN
      REWRITE_TAC[RATIONAL_FIELD_CLAUSES; IN_ELIM_THM];
      ALL_TAC] THEN
    MATCH_MP_TAC(SET_RULE `(t:A->bool) SUBSET u ==> (x:A) IN t ==> x IN u`) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
    ASM_REWRITE_TAC[SING_SUBSET; EMPTY_SUBSET] THEN ASM_MESON_TAC[subfield_of;
                                                                  subring_of];
    ALL_TAC] THEN
  ABBREV_TAC
   `Pj = (\v:1->num. ring_sum (laurent_field rational_field) (0..m)
           (\b. ring_mul (laurent_field rational_field)
                 (laurent_const rational_field
                   (ring_of_int rational_field ((c:num->num->int) (v one) b)))
                 (ring_pow (laurent_field rational_field)
                   (modular_jq rational_field) b)))` THEN
  MP_TAC(ISPECL [`rational_field`; `c:num->num->int`; `m:num`;
                 `dedekind_psi p`; `modular_jq rational_field`]
    LAURENT_ZPOLY2_SLICE) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rational_field`; `c:num->num->int`; `m:num`;
                 `dedekind_psi p`; `modular_jq rational_field`]
    LAURENT_ZPOLY2_SLICE_MONIC_COEFF) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(Pj:(1->num)->(((1->num)->real)#((1->num)->real)->bool)) IN
      ring_carrier(poly_ring kf (:1))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `s:(((1->num)->real)#((1->num)->real)->
       bool)->bool`; `c:num->num->int`;
                   `m:num`; `modular_jq rational_field`]
      LAURENT_ZPOLY2_SLICE_IN_SUBFIELD) THEN
    ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_0 kf = ring_0(laurent_field rational_field) /\
    ring_1 kf = ring_1(laurent_field rational_field)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "kf" THEN REWRITE_TAC[SUBFIELD_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_polynomial kf
                 (Pj:(1->num)->((1->num)->real)#((1->num)->real)->bool)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(Pj:(1->num)->((1->num)->real)#((1->num)->real)->bool) IN
                 ring_carrier(poly_ring kf (:1))` THEN
    SIMP_TAC[POLY_RING; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `poly_deg kf
                 (Pj:(1->num)->((1->num)->real)#((1->num)->real)->bool) =
                p + 1`
  ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> rand(concl th) = `p + 1`))
       THEN
    ASM_SIMP_TAC[POLY_DEG_EQ_COEFF_EQ] THEN CONJ_TAC THENL
     [X_GEN_TAC `d:num` THEN DISCH_TAC THEN
      TRANS_TAC LE_TRANS `poly_deg (laurent_field rational_field)
                    (Pj:(1->num)->((1->num)->real)#((1->num)->real)->bool)` THEN
      CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
      MATCH_MP_TAC COEFF_NONZERO_LE_DEG THEN
      CONJ_TAC THENL [ALL_TAC; ASM_SMT_TAC[]] THEN
      UNDISCH_TAC `(Pj:(1->num)->((1->num)->real)#((1->num)->real)->bool) IN
                   ring_carrier(poly_ring (laurent_field rational_field) (:1))`
      THEN SIMP_TAC[POLY_RING; IN_ELIM_THM];
      DISJ2_TAC THEN ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[FIELD_NONTRIVIAL]];
    ALL_TAC] THEN
  SUBGOAL_THEN `monic kf (Pj:(1->num)->(((1->num)->real)#((1->num)->real)->
      bool))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[monic] THEN
    REWRITE_TAC[GSYM(ASSUME `dedekind_psi p = p + 1`)] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `1`] ROOT_OF_UNITY_RATIONAL_AUTOMORPHISM_EXISTS) THEN
  ASM_REWRITE_TAC[COPRIME_1] THEN
  DISCH_THEN(X_CHOOSE_THEN `K:(real#num)ring`
   (X_CHOOSE_THEN `e:real->real#num`
    (X_CHOOSE_THEN `z:real#num` STRIP_ASSUME_TAC))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPEC `K:(real#num)ring` LAURENT_FIELD) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPEC `K:(real#num)ring` MODULAR_JQ) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ABBREV_TAC `H = laurent_coeffmap (rational_field,K:(real#num)ring) e` THEN
  SUBGOAL_THEN
   `ring_homomorphism(laurent_field rational_field,
                      laurent_field (K:(real#num)ring)) (H:(((1->num)->real)#
                          ((1->num)->real)->bool)->(((1->num)->real#num)#((1->
                              num)->real#num)->bool)) /\
    ring_homomorphism(laurent_field rational_field,
                      laurent_field rational_field)
     (laurent_qexpand rational_field p)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "H" THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_LAURENT_COEFFMAP;
      MATCH_MP_TAC RING_HOMOMORPHISM_LAURENT_QEXPAND] THEN
    ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_monomorphism(laurent_field rational_field,
                      laurent_field (K:(real#num)ring))
     ((H:(((1->num)->real)#((1->num)->real)->bool)->(((1->num)->real#num)#((1->
         num)->real#num)->bool)) o laurent_qexpand rational_field p)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `laurent_field rational_field` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension(kf,laurent_field (K:(real#num)ring))
     ((H:(((1->num)->real)#((1->num)->real)->bool)->(((1->num)->real#num)#((1->
         num)->real#num)->bool)) o laurent_qexpand rational_field p) /\
    ring_homomorphism(kf,laurent_field (K:(real#num)ring))
     ((H:(((1->num)->real)#((1->num)->real)->bool)->(((1->num)->real#num)#((1->
         num)->real#num)->bool)) o laurent_qexpand rational_field p)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN CONJ_TAC THENL
     [EXPAND_TAC "kf" THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBFIELD_GENERATED THEN
      ASM_SMT_TAC[ring_monomorphism];
      DISCH_TAC THEN ASM_REWRITE_TAC[field_extension] THEN
      MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
      ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(H:(((1->num)->real)#((1->num)->real)->bool)->(((1->num)->real#
      num)#((1->num)->real#num)->bool)) (modular_jq rational_field) = modular_jq
          K`
  ASSUME_TAC THENL
   [EXPAND_TAC "H" THEN MATCH_MP_TAC MODULAR_JQ_COEFFMAP THEN
    ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((H:(((1->num)->real)#((1->num)->real)->bool)->(((1->num)->real#num)#((1->
       num)->real#num)->bool)) o laurent_qexpand rational_field p) o (Pj:(1->
           num)->(((1->num)->real)#((1->num)->real)->bool)) =
    H o (\v:1->num. ring_sum (laurent_field rational_field) (0..m)
           (\b. ring_mul (laurent_field rational_field)
                 (laurent_const rational_field
                   (ring_of_int rational_field ((c:num->num->int) (v one) b)))
                 (ring_pow (laurent_field rational_field)
                   (laurent_qexpand rational_field p
                     (modular_jq rational_field)) b)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM o_ASSOC] THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL [`rational_field`; `rational_field`;
                   `laurent_qexpand rational_field p`; `c:num->num->int`;
                   `m:num`; `modular_jq rational_field`]
      LAURENT_ZPOLY2_SLICE_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(z = ring_0(K:(real#num)ring))` ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`K:(real#num)ring`; `z:real#num`] RING_POW_RING_ORDER) THEN
    ASM_SIMP_TAC[RING_POW_ZERO; RING_0] THEN
    ASM_SMT_TAC[FIELD_NONTRIVIAL; TRIVIAL_RING_10];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b. ~(ring_pow K z b = ring_0(K:(real#num)ring)) /\
        ring_pow K z b IN ring_carrier K /\
        laurent_qtwist K (ring_pow K z b) (modular_jq K) IN
        ring_carrier(laurent_field (K:(real#num)ring))`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    SUBGOAL_THEN `~(ring_pow K z b = ring_0(K:(real#num)ring)) /\
                  ring_pow K z b IN ring_carrier K` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0]; ASM_REWRITE_TAC[]] THEN
    MP_TAC(ISPECL [`K:(real#num)ring`; `ring_pow K (z:real#num) b`]
      RING_HOMOMORPHISM_LAURENT_QTWIST) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o REWRITE_RULE[ring_homomorphism]) THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`K:(real#num)ring`; `e:real->real#num`; `z:real#num`;
                 `p:num`; `1`; `c:num->num->int`; `m:num`; `1`;
                 `((H:(((1->num)->real)#((1->num)->real)->bool)->(((1->num)->
                     real#num)#((1->num)->real#num)->bool)) o laurent_qexpand
                         rational_field p) o
                  (Pj:(1->num)->(((1->num)->real)#((1->num)->real)->bool))`]
    MODULAR_PHIGEN_SLOT_ROOTS) THEN
  MP_TAC(ISPECL [`K:(real#num)ring`; `e:real->real#num`; `z:real#num`;
                 `p:num`; `1`; `c:num->num->int`; `m:num`; `1`;
                 `((H:(((1->num)->real)#((1->num)->real)->bool)->(((1->num)->
                     real#num)#((1->num)->real#num)->bool)) o laurent_qexpand
                         rational_field p) o
                  (Pj:(1->num)->(((1->num)->real)#((1->num)->real)->bool))`]
    MODULAR_PHIGEN_SLOT_SEPARABLE) THEN
  REWRITE_TAC[MULT_CLAUSES; ARITH_EQ] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "roots")) THEN
  ABBREV_TAC `Fp = ((H:(((1->num)->real)#((1->num)->real)->bool)->(((1->num)->
      real#num)#((1->num)->real#num)->bool)) o laurent_qexpand rational_field p)
          o
                   (Pj:(1->num)->(((1->num)->real)#((1->num)->real)->bool))`
                       THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check
   (fun th -> try lhs(concl th) = `Fp:(1->num)->(((1->num)->real#num)#((1->
       num)->real#num)->bool)` with Failure _ -> false)) THEN
  SUBGOAL_THEN
   `{y | y IN ring_carrier(laurent_field K) /\
         poly_eval (laurent_field (K:(real#num)ring)) (Fp:(1->num)->(((1->num)->
             real#num)#((1->num)->real#num)->bool)) y =
         ring_0 (laurent_field K)} =
    laurent_qexpand K (p * p) (modular_jq K) INSERT
    IMAGE (\b. laurent_qtwist K (ring_pow K z b) (modular_jq K)) {b | b < p}`
  ASSUME_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `y:(((1->num)->real#num)#((1->
       num)->real#num)->bool)` THEN
    REWRITE_TAC[IN_ELIM_THM; IN_INSERT; IN_IMAGE] THEN
    ASM_CASES_TAC `y IN ring_carrier(laurent_field (K:(real#num)ring))` THEN
    ASM_REWRITE_TAC[] THENL
     [USE_THEN "roots" (MP_TAC o C MATCH_MP
        (ASSUME `y IN ring_carrier(laurent_field (K:(real#num)ring))`) o
        SPEC `y:(((1->num)->real#num)#((1->num)->real#num)->bool)`) THEN
      ASM_SIMP_TAC[LAURENT_QEXPAND_1] THEN MESON_TAC[];
      ASM_SMT_TAC[LAURENT_QEXPAND; MULT_EQ_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN `poly_separable kf (Pj:(1->num)->(((1->num)->real)#((1->num)->
      real)->bool))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`kf:(((1->num)->real)#((1->num)->real)->bool) ring`;
       `laurent_field (K:(real#num)ring)`;
                   `(H:(((1->num)->real)#((1->num)->real)->bool)->(((1->num)->
                       real#num)#((1->num)->real#num)->bool)) o laurent_qexpand
                           rational_field p`;
                   `Pj:(1->num)->(((1->num)->real)#((1->num)->real)->bool)`]
      POLY_SEPARABLE_FROM_MONOMORPHIC_IMAGE) THEN
    ASM_SMT_TAC[field_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow K z p = ring_1 (K:(real#num)ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_POW_RING_ORDER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(H:(((1->num)->real)#((1->num)->real)->bool)->(((1->num)->real#num)#((1->
       num)->real#num)->bool)) (laurent_qexpand rational_field p
     (laurent_qexpand rational_field p (modular_jq rational_field))) =
    laurent_qexpand K (p * p) (modular_jq K)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[LAURENT_QEXPAND_QEXPAND; FIELD_RATIONAL_FIELD] THEN
    MP_TAC(ISPECL [`rational_field`; `K:(real#num)ring`; `e:real->real#num`;
                   `(p:num) * p`; `modular_jq rational_field`]
      LAURENT_COEFFMAP_QEXPAND) THEN
    ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; MULT_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_irreducible (poly_ring kf (:1)) (Pj:(1->num)->(((1->num)->
      real)#((1->num)->real)->bool))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL
     [`(H:(((1->num)->real)#((1->num)->real)->bool)->(((1->num)->real#num)#((1->
         num)->real#num)->bool)) o laurent_qexpand rational_field p`; `kf:(((1->
             num)->real)#((1->num)->real)->bool) ring`;
      `laurent_field (K:(real#num)ring)`;
      `Pj:(1->num)->(((1->num)->real)#((1->num)->real)->bool)`; `laurent_qtwist
          K (z:real#num)`;
      `laurent_qexpand K (p * p) (modular_jq (K:(real#num)ring))`;
      `\b. laurent_qtwist K (ring_pow K z b) (modular_jq (K:(real#num)ring))`;
      `p:num`]
     POLY_IRREDUCIBLE_CYCLIC_ROOTS) THEN
    ASM_REWRITE_TAC[poly_splits_over] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_LAURENT_QTWIST THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `c:(((1->num)->real)#((1->num)->real)->bool)` THEN DISCH_TAC
          THEN
      SUBGOAL_THEN `(c:(((1->num)->real)#((1->num)->real)->bool)) IN
          ring_carrier(laurent_field rational_field)`
      ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`rational_field`; `K:(real#num)ring`; `e:real->real#num`;
                     `c:(((1->num)->real)#((1->num)->real)->bool)`]
                         LAURENT_COEFFMAP) THEN
      ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN STRIP_TAC THEN
      REWRITE_TAC[o_THM] THEN
      MP_TAC(ISPECL [`rational_field`; `K:(real#num)ring`; `e:real->real#num`;
                     `p:num`; `c:(((1->num)->real)#((1->num)->real)->bool)`]
                         LAURENT_COEFFMAP_QEXPAND) THEN
      ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[LAURENT_QTWIST_QEXPAND; LAURENT_QTWIST_1];
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`K:(real#num)ring`; `z:real#num`; `i + 1`]
        RING_POW_MOD_ORDER) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[LAURENT_QTWIST_QTWIST] THEN REWRITE_TAC[GSYM ADD1; ring_pow];
      SUBGOAL_THEN
       `laurent_qexpand K (p * p) (modular_jq K) =
        ((H:(((1->num)->real)#((1->num)->real)->bool)->(((1->num)->real#num)#
            ((1->num)->real#num)->bool)) o laurent_qexpand rational_field p)
         (laurent_qexpand rational_field p (modular_jq rational_field))`
      SUBST1_TAC THENL [ASM_REWRITE_TAC[o_THM]; ALL_TAC] THEN
      REWRITE_TAC[IN_IMAGE; NOT_EXISTS_THM] THEN X_GEN_TAC `c:(((1->num)->real)#
          ((1->num)->real)->bool)` THEN
      STRIP_TAC THEN
      UNDISCH_TAC `~(laurent_qexpand rational_field p
                     (modular_jq rational_field) IN s)` THEN
      REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `laurent_qexpand rational_field p (modular_jq rational_field) = c`
      (fun th -> ASM_REWRITE_TAC[th]) THEN
      UNDISCH_TAC `ring_monomorphism(laurent_field rational_field,
                      laurent_field (K:(real#num)ring))
                     ((H:(((1->num)->real)#((1->num)->real)->bool)->(((1->num)->
                         real#num)#((1->num)->real#num)->bool)) o
                             laurent_qexpand rational_field p)` THEN
      REWRITE_TAC[ring_monomorphism] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_eval (laurent_field K) (Fp:(1->num)->(((1->num)->real#num)#((1->num)->
       real#num)->bool))
     (laurent_qexpand K (p * p) (modular_jq (K:(real#num)ring))) =
    ring_0 (laurent_field K)`
  ASSUME_TAC THENL
   [USE_THEN "roots" (MP_TAC o SPEC
      `laurent_qexpand K (p * p) (modular_jq (K:(real#num)ring))`) THEN
    ASM_SIMP_TAC[LAURENT_QEXPAND; MULT_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((H:(((1->num)->real)#((1->num)->real)->bool)->(((1->num)->real#num)#((1->
       num)->real#num)->bool)) o laurent_qexpand rational_field p) o
    (\v:1. laurent_qexpand rational_field p (modular_jq rational_field)) =
    (\v:1. laurent_qexpand K (p * p) (modular_jq (K:(real#num)ring)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_extend (kf,laurent_field rational_field) I
     (\v:1. laurent_qexpand rational_field p (modular_jq rational_field))
     (Pj:(1->num)->(((1->num)->real)#((1->num)->real)->bool)) =
    ring_0 (laurent_field rational_field)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`laurent_field rational_field`;
                   `laurent_field (K:(real#num)ring)`;
                   `(H:(((1->num)->real)#((1->num)->real)->bool)->(((1->num)->
                       real#num)#((1->num)->real#num)->bool)) o laurent_qexpand
                           rational_field p`;
                   `poly_extend (kf,laurent_field rational_field) I
                     (\v:1. laurent_qexpand rational_field p
                       (modular_jq rational_field)) (Pj:(1->num)->(((1->num)->
                           real)#((1->num)->real)->bool))`]
      RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[POLY_EXTEND] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`kf:(((1->num)->real)#((1->num)->real)->bool) ring`;
        `laurent_field rational_field`;
                   `laurent_field (K:(real#num)ring)`; `I:(((1->num)->real)#
                       ((1->num)->real)->bool)->(((1->num)->real)#((1->num)->
                           real)->bool)`; `(:1)`;
                   `\v:1. laurent_qexpand rational_field p
                           (modular_jq rational_field)`;
                   `(H:(((1->num)->real)#((1->num)->real)->bool)->(((1->num)->
                       real#num)#((1->num)->real#num)->bool)) o laurent_qexpand
                           rational_field p`;
                   `Pj:(1->num)->(((1->num)->real)#((1->num)->real)->bool)`]
      POLY_EXTEND_HOMOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNIV] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `laurent_field rational_field` THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[I_O_ID] THEN
    ASM_SIMP_TAC[POLY_EXTEND_EVALUATE] THEN
    ASM_REWRITE_TAC[GSYM poly_eval];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `algebraic_over (kf,laurent_field rational_field) I
     (laurent_qexpand rational_field p (modular_jq rational_field))`
  ASSUME_TAC THENL
   [REWRITE_TAC[algebraic_over] THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `Pj:(1->num)->(((1->num)->real)#((1->num)->real)->bool)` THEN
    ASM_REWRITE_TAC[el 1 (CONJUNCTS POLY_RING_CLAUSES)] THEN
    DISCH_THEN(MP_TAC o AP_TERM `poly_deg (kf:(((1->num)->real)#((1->num)->
        real)->bool) ring):((1->num)->(((1->num)->real)#((1->num)->real)->
            bool))->num`) THEN
    ASM_REWRITE_TAC[POLY_DEG_0] THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:(((1->num)->real)#((1->num)->real)->bool)->(((1->num)->
      real)#((1->num)->real)->bool)`; `kf:(((1->num)->real)#((1->num)->real)->
          bool) ring`; `laurent_field rational_field`;
                 `laurent_qexpand rational_field p (modular_jq rational_field)`;
                 `Pj:(1->num)->(((1->num)->real)#((1->num)->real)->bool)`]
    MINIMAL_POLYNOMIAL_UNIQUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`I:(((1->num)->real)#((1->num)->real)->bool)->(((1->num)->
      real)#((1->num)->real)->bool)`; `kf:(((1->num)->real)#((1->num)->real)->
          bool) ring`; `laurent_field rational_field`;
                 `laurent_qexpand rational_field p (modular_jq rational_field)`]
    SUBFIELD_GENERATED_SIMPLE_ALGEBRAIC) THEN
  ASM_REWRITE_TAC[IMAGE_I] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

the_interface := modcurve_jqsqdeg_saved_interface;;
