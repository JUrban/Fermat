(* ========================================================================= *)
(* Denominators of the q-expansion of the Fricke transform of a modular      *)
(* form on Gamma1(N). If N^a times every q-coefficient of f is an algebraic  *)
(* integer, then some fixed nonzero integer D times every q-coefficient of   *)
(* f|W_N is an algebraic integer. The proof expands f in a basis of forms    *)
(* with integral q-expansions (coefficients algebraic over Q), applies the   *)
(* Fricke decomposition of FLT/mf_frickesum.ml to each basis form (inside    *)
(* an algebraic closure of Q embedded in C) and clears the finitely many     *)
(* denominators.                                                             *)
(*                                                                           *)
(* Theorems (the slash has no determinant factor, as in                      *)
(* FLT/mf_frickesum.ml):                                                     *)
(*   EXISTS_SUM_SMUL_EQ_OF_ISINTEGRALQEXP_GAMMA1                             *)
(*   EXISTS_SUM_SMUL_EQ_OF_QEXPANSION_COEFF_MEM                              *)
(*   EXISTS_NE_ZERO_ISINTEGRAL_MUL_QEXPANSION_SLASH_FRICKE_COEFF             *)
(*                                                                           *)
(* The other theorems are general lemmas. PRIME_SUBFIELD_FIELD_OF_FRACTIONS_ *)
(* CHAR_0 is a copy of FIELD_OF_FRACTIONS_PRIME_SUBFIELD_CHAR_0 of           *)
(* FLT/localfield_l2g.ml (outside this closure); one direction of            *)
(* COMPLEX_ALGEBRAIC_INTEGER_EQ_INTEGRAL_ELEMENT follows a local lemma of    *)
(* FLT/mf_eisbernoulli.ml.                                                   *)
(* ========================================================================= *)

needs "Library/agm.ml";;
needs "Library/multiplicative.ml";;
needs "Examples/mangoldt.ml";;
needs "100/dirichlet.ml";;
needs "Library/modules.ml";;
needs "Library/vectorspaces.ml";;
needs "Library/pidmodules.ml";;
needs "Library/matrix_groups.ml";;
needs "Library/linear_algebra.ml";;
needs "Library/tensor.ml";;
needs "Algebra/localization.ml";;
needs "Algebra/algebras.ml";;
needs "Algebra/primes.ml";;
needs "Algebra/integral.ml";;
needs "Algebra/completion.ml";;
needs "Library/primitive.ml";;
needs "EC/misc.ml";;
needs "EC/weierstrass.ml";;
needs "ANT/ufd.ml";;
needs "ANT/integral_primes.ml";;
needs "ANT/valuation_ring.ml";;
needs "ANT/dedekind_absolute.ml";;
needs "ANT/linear_forms.ml";;
needs "ANT/hermite_inequality.ml";;
needs "ANT/dedekind_extension.ml";;
needs "ANT/classgroup_group.ml";;
needs "ANT/fractional_ideals.ml";;
needs "ANT/dedekind_criteria.ml";;
needs "ANT/ramification.ml";;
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
needs "ANT/hilbert_formula.ml";;
needs "ANT/dedekind_zeta.ml";;
needs "ANT/frobenius_density.ml";;
needs "ANT/make.ml";;
needs "Multivariate/profinite_groups.ml";;
needs "Multivariate/infinite_galois.ml";;
needs "Algebra/primary.ml";;
needs "Algebra/artinian.ml";;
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
needs "100/sqrt.ml";;
needs "Algebra/nullstellensatz.ml";;
needs "Algebra/dimension.ml";;
needs "Permutation/morelist.ml";;
needs "Permutation/permuted.ml";;
needs "Algebra/regular.ml";;
needs "Algebra/completelocal.ml";;
needs "Algebra/dvr.ml";;
needs "Algebra/flatness.ml";;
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
needs "Multivariate/gamma.ml";;
needs "Multivariate/lpspaces.ml";;
needs "100/fourier.ml";;
needs "Library/ringtheory.ml";;
needs "Library/integer.ml";;
needs "Library/ring_det.ml";;
needs "Library/fieldtheory.ml";;
needs "Library/galois.ml";;
needs "ANT/integral.ml";;
needs "ANT/power_basis_extension.ml";;
needs "FLT/mf_frickesum.ml";;
needs "Library/agm.ml";;
needs "Library/agm.ml";;
needs "Library/agm.ml";;
needs "Library/agm.ml";;
needs "FLT/mf_twistflat.ml";;
needs "FLT/mf_g0ptrace.ml";;
needs "FLT/mf_qexp_small_lemmas.ml";;
needs "FLT/level_n_conjugate.ml";;

let mf_frickedenom_saved_interface = !the_interface;;
prioritize_real();;

let FBASIS_RATIONAL_QCOEFF_SUM_SMUL_INTEGRAL_QEXP = prove
 (`!N k (B:(complex->complex)->bool) (h:complex->complex).
     ~(N = 0) /\ fbasis {f | modular_form k (congruence_subgroup_1 N) f} B /\
     (!f n. f IN B ==> ?r. rational r /\ qcoefficient (&1) f n = Cx r) /\
     modular_form k (congruence_subgroup_1 N) h
     ==> ?n (c:num->complex) (G:num->complex->complex)
           (p:num->(1->num)->int).
           (!i. i < n
                ==> modular_form k (congruence_subgroup_1 N) (G i) /\
                    is_integral_qexp (G i) (p i)) /\
           (!z. z IN upper_halfplane
            ==> h z = vsum {i:num | i < n} (\i. c i * G i z))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[fbasis; findep; SUBSET; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(MATCH_MP th (ASSUME `modular_form k (congruence_subgroup_1 N)
        (h:complex->complex)`))) THEN
  DISCH_THEN(X_CHOOSE_THEN `a:(complex->complex)->complex` (LABEL_TAC "a")) THEN
  SUBGOAL_THEN
   `!b:complex->complex. b IN B
      ==> ?(D:int) (q:(1->num)->int).
            ~(D = &0) /\ is_integral_qexp (\z. Cx(real_of_int D) * b z) q`
  MP_TAC THENL
   [X_GEN_TAC `b:complex->complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`N:num`; `k:num`; `b:complex->complex`]
      GAMMA1_INTEGRAL_QEXP_CMUL_OF_RATIONAL_QCOEFF) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; MESON_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  DISCH_THEN(X_CHOOSE_THEN `D:(complex->complex)->int` (X_CHOOSE_THEN
    `q:(complex->complex)->(1->num)->int` (LABEL_TAC "Dq"))) THEN
  MP_TAC(ISPECL [`B:(complex->complex)->bool`;
                 `CARD(B:(complex->complex)->bool)`] HAS_SIZE_INDEX) THEN
  ASM_REWRITE_TAC[HAS_SIZE; EXISTS_UNIQUE_THM] THEN
  ABBREV_TAC `n = CARD(B:(complex->complex)->bool)` THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num->complex->complex` (CONJUNCTS_THEN2
    (LABEL_TAC "eB") (LABEL_TAC "eU"))) THEN
  MAP_EVERY EXISTS_TAC
   [`n:num`;
    `\i:num. (a:(complex->complex)->complex) ((e:num->complex->complex) i) /
         Cx(real_of_int((D:(complex->complex)->int) (e i)))`;
    `\(i:num) z. Cx(real_of_int((D:(complex->complex)->int) (e i))) *
           (e:num->complex->complex) i z`;
    `\i:num. (q:(complex->complex)->(1->num)->int)
             ((e:num->complex->complex) i)`] THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REMOVE_THEN "Dq" (MP_TAC o SPEC `(e:num->complex->complex) i`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th]) THEN
    MATCH_MP_TAC MODULAR_FORM_CMUL THEN REWRITE_TAC[ETA_AX] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  REMOVE_THEN "a" (fun th -> ASM_SIMP_TAC[th]) THEN
  SUBGOAL_THEN `B = IMAGE (e:num->complex->complex) {i:num | i < n}`
  (fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [th]) THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) VSUM_IMAGE o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM; FINITE_NUMSEG_LT] THEN
    MAP_EVERY X_GEN_TAC [`x:num`; `y:num`] THEN
    STRIP_TAC THEN
    USE_THEN "eU" (MP_TAC o SPEC `(e:num->complex->complex) x`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:num` THEN
  REWRITE_TAC[IN_ELIM_THM; o_THM] THEN DISCH_TAC THEN
  REMOVE_THEN "Dq" (MP_TAC o SPEC `(e:num->complex->complex) i`) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `~(Cx(real_of_int((D:(complex->complex)->int) (e(i:num)))) = Cx(&0))`
  MP_TAC THENL
   [REWRITE_TAC[CX_INJ; GSYM int_of_num_th; GSYM int_eq] THEN
    ASM_REWRITE_TAC[];
    CONV_TAC COMPLEX_FIELD]);;

let EXISTS_SUM_SMUL_EQ_OF_ISINTEGRALQEXP_GAMMA1 = prove
 (`!N k (Fq:complex->complex).
     ~(N = 0) /\ modular_form k (congruence_subgroup_1 N) Fq
     ==> ?n (c:num->complex) (G:num->complex->complex)
           (p:num->(1->num)->int).
           (!i. i < n
                ==> modular_form k (congruence_subgroup_1 N) (G i) /\
                    is_integral_qexp (G i) (p i)) /\
           (!z. z IN upper_halfplane
            ==> Fq z = vsum {i:num | i < n} (\i. c i * G i z))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `k:num`] MF_GAMMA1_BASIS_QCOEFF_RATIONAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:(complex->complex)->bool` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC FBASIS_RATIONAL_QCOEFF_SUM_SMUL_INTEGRAL_QEXP THEN
  EXISTS_TAC `B:(complex->complex)->bool` THEN ASM_REWRITE_TAC[]);;

let MODULAR_FORM_FINDEP_SUBFIELD_COEFFS = prove
 (`!k N (K0:complex->bool) (B:(complex->complex)->bool)
    (d:(complex->complex)->complex) (f:complex->complex).
     K0 subfield_of complex_ring /\ findep B /\
     (!g. g IN B ==> modular_form k (congruence_subgroup_1 N) g /\
                     !n. qcoefficient (&1) g n IN K0) /\
     modular_form k (congruence_subgroup_1 N) f /\
         (!n. qcoefficient (&1) f n IN K0) /\
     (!z. z IN upper_halfplane ==> f z = vsum B (\g. d g * g z))
     ==> !g. g IN B ==> d g IN K0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(B:(complex->complex)->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[findep]; ALL_TAC] THEN
  SUBGOAL_THEN `!g:complex->complex. g IN B ==> qexp1 g` ASSUME_TAC THENL
   [ASM_MESON_TAC[QEXP1_MODULAR_FORM_TPOW; CONGRUENCE_SUBGROUP_1_TRANSLATION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. qcoefficient (&1) (f:complex->complex) n =
        vsum B (\g. d g * qcoefficient (&1) g n)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    SUBGOAL_THEN `qcoefficient (&1) (f:complex->complex) =
       qcoefficient (&1) (\z. vsum B (\g. d g * (g:complex->complex) z))`
    SUBST1_TAC THENL
    [MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
     ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`\g:complex->complex. g`;
                   `d:(complex->complex)->complex`;
                   `B:(complex->complex)->bool`] QCOEFF_VSUM_QEXP1) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[BETA_RULE th]);
    ALL_TAC] THEN
  X_GEN_TAC `g:complex->complex` THEN DISCH_TAC THEN
  MATCH_MP_TAC SUBFIELD_COMPLEX_FIXED_BY_AUTOMORPHISMS THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `sg:complex->complex` THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(complex_ring,complex_ring)
                  (sg:complex->complex)` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_AUTOMORPHISM_IMP_ENDOMORPHISM; ring_endomorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN upper_halfplane
        ==> vsum B (\g. (sg:complex->complex)(d g) * (g:complex->complex) z) =
            f z`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:num`; `congruence_subgroup_1 N`;
      `\z. vsum B (\g. (sg:complex->complex)(d g) * (g:complex->complex) z)`;
      `f:complex->complex`] MODULAR_FORM_EQ_QCOEFF) THEN
    REWRITE_TAC[CONGRUENCE_SUBGROUP_1_TRANSLATION] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MP_TAC(ISPECL
               [`k:num`; `congruence_subgroup_1 N`; `\g:complex->complex. g`;
                       `\g:complex->complex. (sg:complex->complex)(d g)`;
                       `B:(complex->complex)->bool`] MODULAR_FORM_VSUM) THEN
        ASM_SIMP_TAC[];
        X_GEN_TAC `n:num` THEN
        MP_TAC(ISPECL [`\g:complex->complex. g`;
                       `\g:complex->complex. (sg:complex->complex)(d g)`;
                       `B:(complex->complex)->bool`] QCOEFF_VSUM_QEXP1) THEN
        ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
        DISCH_THEN(fun th -> REWRITE_TAC[BETA_RULE th]) THEN BETA_TAC THEN
        MP_TAC(ISPECL [`K0:complex->bool`; `sg:complex->complex`;
          `B:(complex->complex)->bool`; `d:(complex->complex)->complex`;
          `\g:complex->complex. qcoefficient (&1) g n`] TWF_SG_VSUM) THEN
        ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        REWRITE_TAC[GSYM(ASSUME `!n. qcoefficient (&1) (f:complex->complex) n =
                       vsum B (\g. d g * qcoefficient (&1) g n)`)] THEN
        ASM_SMT_TAC[]];
      SIMP_TAC[]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o
    SPEC `\g:complex->complex. (d:(complex->complex)->complex) g -
                               (sg:complex->complex)(d g)` o
    CONJUNCT2 o GEN_REWRITE_RULE I [findep]) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN BETA_TAC THEN
    ASM_SIMP_TAC[COMPLEX_SUB_RDISTRIB; VSUM_SUB] THEN
    MATCH_MP_TAC(COMPLEX_RING `a = b ==> a - b = Cx(&0)`) THEN
    ASM_SIMP_TAC[];
    DISCH_THEN(MP_TAC o SPEC `g:complex->complex`) THEN
    ASM_REWRITE_TAC[COMPLEX_SUB_0] THEN MESON_TAC[]]);;

let VSUM_REINDEX_SUBSET_IMAGE = prove
 (`!(G:num->complex->complex) (B:(complex->complex)->bool) n
    (d:(complex->complex)->complex) z.
     (!b. b IN B ==> ?i. i < n /\ G i = b)
     ==> vsum B (\b. d b * b z) =
         vsum {i | i < n}
          (\i. (if G i IN B /\ (@j. j < n /\ G j = G i) = i
                then d(G i) else Cx(&0)) * G i z)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `s = {i | i < n /\ (G:num->complex->complex) i IN B /\
                       (@j. j < n /\ G j = G i) = i}` THEN
  TRANS_TAC EQ_TRANS
   `vsum (IMAGE (G:num->complex->complex) s) (\b. d b * b z)` THEN
  CONJ_TAC THENL
   [AP_THM_TAC THEN AP_TERM_TAC THEN EXPAND_TAC "s" THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `b:complex->complex` THEN EQ_TAC THENL
     [DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `b:complex->complex`) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
      MP_TAC(BETA_RULE(ISPECL [`\j. j < n /\ (G:num->complex->complex) j = b`;
                               `i:num`] SELECT_AX)) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      EXISTS_TAC `@j. j < n /\ (G:num->complex->complex) j = b` THEN
      ASM_REWRITE_TAC[];
      STRIP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(s:num->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{i:num | i < n}` THEN
    SIMP_TAC[FINITE_NUMSEG_LT; SUBSET; IN_ELIM_THM];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) VSUM_IMAGE o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "s" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      concl th = `(G:num->complex->complex) x = G y`)) THEN
    ASM_SMT_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  CONV_TAC SYM_CONV THEN
  TRANS_TAC EQ_TRANS
   `vsum {i:num | i < n}
      (\i. if (G:num->complex->complex) i IN B /\
              (@j. j < n /\ G j = G i) = i
           then (d:(complex->complex)->complex)(G i) * G i z else vec 0)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN GEN_TAC THEN DISCH_TAC THEN BETA_TAC THEN
    COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0];
    REWRITE_TAC[GSYM VSUM_RESTRICT_SET] THEN EXPAND_TAC "s" THEN
    REWRITE_TAC[IN_ELIM_THM; o_DEF]]);;

let EXISTS_SUM_SMUL_EQ_OF_QEXPANSION_COEFF_MEM = prove
 (`!N k (K0:complex->bool) (Fq:complex->complex).
     ~(N = 0) /\ K0 subfield_of complex_ring /\
     modular_form k (congruence_subgroup_1 N) Fq /\
         (!n. qcoefficient (&1) Fq n IN K0)
     ==> ?n (c:num->complex) (G:num->complex->complex)
           (p:num->(1->num)->int).
           (!i. i < n ==> c i IN K0) /\
           (!i. i < n
                ==> modular_form k (congruence_subgroup_1 N) (G i) /\
                    is_integral_qexp (G i) (p i)) /\
           (!z. z IN upper_halfplane
            ==> Fq z = vsum {i:num | i < n} (\i. c i * G i z))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `k:num`; `Fq:complex->complex`]
    EXISTS_SUM_SMUL_EQ_OF_ISINTEGRALQEXP_GAMMA1) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `c:num->complex`;
    `G:num->complex->complex`; `p:num->(1->num)->int`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "Fc")) THEN
  ABBREV_TAC `U = IMAGE (G:num->complex->complex) {i:num | i < n}` THEN
  SUBGOAL_THEN `FINITE(U:(complex->complex)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "U" THEN SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `!u. u IN U ==> ?i. i < n /\ (G:num->complex->complex) i = u`
  ASSUME_TAC THENL
   [EXPAND_TAC "U" THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`{f:complex->complex | ?d. !z. z IN upper_halfplane
      ==> f z = vsum U (\b. d b * b z)}`;
    `U:(complex->complex)->bool`] FBASIS_SUBSET_OF_SPANNING) THEN
  ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ANTS_TAC THENL
   [X_GEN_TAC `u:complex->complex` THEN DISCH_TAC THEN
    EXISTS_TAC `\b:complex->complex. if b = u then Cx(&1) else Cx(&0)` THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `vsum U (\b. (\b:complex->complex. if b = u then Cx(&1) else Cx(&0)) b *
                  b z) =
      vsum U (\b. if b = u then (u:complex->complex) z else vec 0)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `b:complex->complex` THEN
      DISCH_TAC THEN BETA_TAC THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_LID; COMPLEX_MUL_LZERO; COMPLEX_VEC_0];
      ASM_REWRITE_TAC[VSUM_DELTA]];
    DISCH_THEN(X_CHOOSE_THEN `B:(complex->complex)->bool` STRIP_ASSUME_TAC)]
        THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [fbasis]) THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
    (MP_TAC o SPEC `Fq:complex->complex`))) THEN
  ANTS_TAC THENL
   [EXISTS_TAC `\w:complex->complex.
      vsum {i | i IN {i:num | i < n} /\ (G:num->complex->complex) i = w}
             (c:num->complex)` THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    USE_THEN "Fc" (fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `z:complex IN upper_halfplane`)]) THEN
    EXPAND_TAC "U" THEN BETA_TAC THEN
    MATCH_MP_TAC TWF_FAMILY_TO_SET THEN REWRITE_TAC[FINITE_NUMSEG_LT];
    DISCH_THEN(X_CHOOSE_THEN `d:(complex->complex)->complex`
      (LABEL_TAC "Fd"))] THEN
  SUBGOAL_THEN `!b. b IN B ==> (d:(complex->complex)->complex) b IN K0`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULAR_FORM_FINDEP_SUBFIELD_COEFFS THEN
    MAP_EVERY EXISTS_TAC [`k:num`; `N:num`; `Fq:complex->complex`] THEN
    ASM_REWRITE_TAC[] THEN
    TRY(CONJ_TAC THENL [ALL_TAC; USE_THEN "Fd" ACCEPT_TAC]) THEN
    X_GEN_TAC `g:complex->complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `?i. i < n /\ (G:num->complex->complex) i = g`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
    SUBGOAL_THEN `modular_form k (congruence_subgroup_1 N)
        ((G:num->complex->complex) i) /\
                  is_integral_qexp (G i) (p i)` MP_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[IS_INTEGRAL_QEXP] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    GEN_TAC THEN MATCH_MP_TAC SUBFIELD_COMPLEX_INTEGER_IN THEN
    ASM_REWRITE_TAC[INTEGER_REAL_OF_INT];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`n:num`;
    `\i. if (G:num->complex->complex) i IN B /\
            (@j. j < n /\ G j = G i) = i
         then (d:(complex->complex)->complex)(G i) else Cx(&0)`;
    `G:num->complex->complex`; `p:num->(1->num)->int`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN BETA_TAC THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`complex_ring`; `K0:complex->bool`] IN_SUBRING_0) THEN
    ASM_SIMP_TAC[SUBFIELD_IMP_SUBRING_OF; COMPLEX_RING_CLAUSES];
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    USE_THEN "Fd" (fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `z:complex IN upper_halfplane`)]) THEN
    MATCH_MP_TAC VSUM_REINDEX_SUBSET_IMAGE THEN ASM_SMT_TAC[]]);;

let COMPLEX_ALGEBRAIC_INTEGER_EQ_INTEGRAL_ELEMENT = prove
 (`!z:complex.
     complex_algebraic_integer z <=>
     integral_element (integer_ring,complex_ring) (ring_of_int complex_ring)
       z`,
  GEN_TAC THEN
  MP_TAC(ISPEC `complex_ring` RING_HOMOMORPHISM_INTEGER_RING_OF_INT) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP INTEGRAL_ELEMENT_EXPLICIT th]) THEN
  SIMP_TAC[COMPLEX_RING_CLAUSES; COMPLEX_RING_POW; COMPLEX_RING_OF_INT;
           COMPLEX_RING_SUM; FINITE_NUMSEG_LT; IN_UNIV; INTEGER_RING] THEN
  REWRITE_TAC[complex_algebraic_integer] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_TAC `c:num->int`)) THEN
    MAP_EVERY EXISTS_TAC [`SUC n`; `\i:num. --((c:num->int) i)`] THEN
    REWRITE_TAC[LT_0] THEN
    SUBGOAL_THEN `{i:num | i < SUC n} = 0..n` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_NUMSEG] THEN ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[int_neg_th; CX_NEG; COMPLEX_MUL_LNEG; VSUM_NEG] THEN
    ASM_REWRITE_TAC[COMPLEX_ADD_RINV];
    DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `c:num->int`
      STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`n - 1`; `\i:num. --((c:num->int) i)`] THEN
    SUBGOAL_THEN `SUC(n - 1) = n /\ {i:num | i < n} = 0..n-1`
     (CONJUNCTS_THEN SUBST_ALL_TAC) THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_NUMSEG] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[int_neg_th; CX_NEG; COMPLEX_MUL_LNEG; VSUM_NEG] THEN
    REWRITE_TAC[COMPLEX_RING `!a b:complex. a = --b <=> a + b = Cx(&0)`] THEN
    FIRST_ASSUM ACCEPT_TAC]);;

let COMPLEX_ALGEBRAIC_INTEGER_CLAUSES = prove
 (`(!m:int. complex_algebraic_integer(Cx(real_of_int m))) /\
   (!n:num. complex_algebraic_integer(Cx(&n))) /\
   (!x y:complex. complex_algebraic_integer x /\ complex_algebraic_integer y
                  ==> complex_algebraic_integer(x + y)) /\
   (!x y:complex. complex_algebraic_integer x /\ complex_algebraic_integer y
                  ==> complex_algebraic_integer(x * y))`,
  REWRITE_TAC[COMPLEX_ALGEBRAIC_INTEGER_EQ_INTEGRAL_ELEMENT] THEN
  MP_TAC(ISPEC `complex_ring` RING_HOMOMORPHISM_INTEGER_RING_OF_INT) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!m:int. integral_element (integer_ring,complex_ring)
              (ring_of_int complex_ring) (Cx(real_of_int m))`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`integer_ring`; `complex_ring`;
                   `ring_of_int complex_ring`; `m:int`]
      INTEGRAL_ELEMENT_IMAGE) THEN
    ASM_REWRITE_TAC[INTEGER_RING; IN_UNIV] THEN
    REWRITE_TAC[COMPLEX_RING_OF_INT];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [GEN_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `&(n:num):int`) THEN
    REWRITE_TAC[int_of_num_th];
    ALL_TAC] THEN
  CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [MP_TAC(ISPECL [`integer_ring`; `complex_ring`;
                   `ring_of_int complex_ring`; `x:complex`; `y:complex`]
      INTEGRAL_ELEMENT_ADD);
    MP_TAC(ISPECL [`integer_ring`; `complex_ring`;
                   `ring_of_int complex_ring`; `x:complex`; `y:complex`]
      INTEGRAL_ELEMENT_MUL)] THEN
  ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES]);;

let COMPLEX_ALGEBRAIC_INTEGER_VSUM = prove
 (`!(f:A->complex) s.
     FINITE s /\ (!i. i IN s ==> complex_algebraic_integer(f i))
     ==> complex_algebraic_integer(vsum s f)`,
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[VSUM_CLAUSES; IN_INSERT; GSYM COMPLEX_VEC_0] THEN
  REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_ALGEBRAIC_INTEGER_CLAUSES] THEN
  MESON_TAC[COMPLEX_ALGEBRAIC_INTEGER_CLAUSES]);;

let ALGEBRAIC_OVER_PRIME_SUBFIELD_INTEGRAL_MULTIPLE =
(* copy of FIELD_OF_FRACTIONS_PRIME_SUBFIELD_CHAR_0, FLT/localfield_l2g.ml *)
  let PRIME_SUBFIELD_FIELD_OF_FRACTIONS_CHAR_0 = prove
 (`!k:A ring.
        field k /\ ring_char k = 0
        ==> field_of_fractions (integer_ring,subfield_generated k {})
                               (ring_of_int k)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[field_of_fractions; INTEGER_RING; IN_UNIV] THEN
  ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED] THEN CONJ_TAC THENL
   [REWRITE_TAC[ring_monomorphism; INTEGER_RING; IN_UNIV] THEN
    ASM_SIMP_TAC[RING_OF_INT_EQ_CHAR_0] THEN
    MP_TAC(ISPEC `subfield_generated (k:A ring) {}`
      RING_HOMOMORPHISM_INTEGER_RING_OF_INT) THEN
    REWRITE_TAC[RING_OF_INT_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  ASM_SIMP_TAC[PRIME_SUBFIELD_CHAR_0; FORALL_IN_GSPEC;
               CONJUNCT2 SUBFIELD_GENERATED;
               RING_OF_INT_SUBFIELD_GENERATED] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`] THEN DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC [`a:int`; `b:int`] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(ring_of_int k b = ring_0(k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_OF_INT_EQ_0_CHAR_0]; ALL_TAC] THEN
  REWRITE_TAC[ring_div] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (RING_RULE
   `ring_mul r y z = ring_1 r ==> ring_mul r y (ring_mul r x z) = (x:A)`)) THEN
  ASM_SIMP_TAC[RING_OF_INT; RING_INV; FIELD_MUL_RINV]) in
  prove
 (`!k:A ring x.
     field k /\ ring_char k = 0 /\
     algebraic_over (subfield_generated k {},k) I x
     ==> ?d. ~(d = &0) /\
             integral_element (integer_ring,k) (ring_of_int k)
               (ring_mul k (ring_of_int k d) x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field_extension(subfield_generated k {},k) (I:A->A)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED]; ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_ring`; `subfield_generated (k:A ring) {}`;
                 `k:A ring`; `ring_of_int(k:A ring)`; `I:A->A`; `x:A`]
    INTEGRAL_ELEMENT_DENOMINATOR) THEN
  ASM_SIMP_TAC[PRIME_SUBFIELD_FIELD_OF_FRACTIONS_CHAR_0] THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[field_extension; INTEGRAL_OVER_FIELD_EQ_ALGEBRAIC;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  REWRITE_TAC[INTEGER_RING; IN_UNIV; I_O_ID; I_THM] THEN
  MESON_TAC[]);;

let COMPLEX_ALGEBRAIC_INTEGER_COMMON_MULTIPLE = prove
 (`!(f:A->complex) s.
     FINITE s /\
     (!i. i IN s
          ==> ?d:int. ~(d = &0) /\
                      complex_algebraic_integer(Cx(real_of_int d) * f i))
     ==> ?d:int. ~(d = &0) /\
                 !i. i IN s
                     ==> complex_algebraic_integer(Cx(real_of_int d) * f i)`,
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[NOT_IN_EMPTY] THEN EXISTS_TAC `&1:int` THEN
    CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `t:A->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  DISCH_THEN(fun ih -> DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
    (MP_TAC o MATCH_MP ih))) THEN
  DISCH_THEN(X_CHOOSE_THEN `y:int` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `x:int` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `x * y:int` THEN ASM_REWRITE_TAC[INT_ENTIRE] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `Cx(real_of_int(x * y)) * (f:A->complex) a =
      Cx(real_of_int y) * (Cx(real_of_int x) * f a)`
    SUBST1_TAC THENL
     [REWRITE_TAC[int_mul_th; CX_MUL] THEN CONV_TAC COMPLEX_RING;
      ASM_MESON_TAC[COMPLEX_ALGEBRAIC_INTEGER_CLAUSES]];
    X_GEN_TAC `i:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `Cx(real_of_int(x * y)) * (f:A->complex) i =
      Cx(real_of_int x) * (Cx(real_of_int y) * f i)`
    SUBST1_TAC THENL
     [REWRITE_TAC[int_mul_th; CX_MUL] THEN CONV_TAC COMPLEX_RING;
      ASM_MESON_TAC[COMPLEX_ALGEBRAIC_INTEGER_CLAUSES]]]);;

let COMPLEX_ALGEBRAIC_INTEGER_IMP_ALGEBRAIC_OVER_PRIME = prove
 (`!w:complex.
     complex_algebraic_integer w
     ==> algebraic_over
          (subfield_generated complex_ring {},complex_ring)
          I w`,
  GEN_TAC THEN REWRITE_TAC[COMPLEX_ALGEBRAIC_INTEGER_EQ_INTEGRAL_ELEMENT] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `field_extension(subfield_generated complex_ring {},
                    complex_ring) (I:complex->complex)`
  ASSUME_TAC THENL
   [REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED; FIELD_COMPLEX_RING];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[GSYM(MATCH_MP INTEGRAL_OVER_FIELD_EQ_ALGEBRAIC th)]) THEN
  MATCH_MP_TAC(ISPECL
   [`integer_ring`; `subfield_generated complex_ring {}`;
    `complex_ring`; `ring_of_int complex_ring`; `I:complex->complex`;
    `w:complex`] INTEGRAL_ELEMENT_INTERMEDIATE) THEN
  ASM_REWRITE_TAC[I_O_ID] THEN CONJ_TAC THENL
   [MP_TAC(ISPEC `subfield_generated complex_ring {}`
      RING_HOMOMORPHISM_INTEGER_RING_OF_INT) THEN
    REWRITE_TAC[RING_OF_INT_SUBFIELD_GENERATED];
    ASM_MESON_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM]]);;

let ALGEBRAIC_OVER_PRIME_COMPLEX_INTEGRAL_MULTIPLE = prove
 (`!z:complex.
     algebraic_over
      (subfield_generated complex_ring {},complex_ring) I z
     ==> ?d:int. ~(d = &0) /\
                 complex_algebraic_integer(Cx(real_of_int d) * z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`complex_ring`; `z:complex`]
    ALGEBRAIC_OVER_PRIME_SUBFIELD_INTEGRAL_MULTIPLE) THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING; RING_CHAR_COMPLEX_RING] THEN
  REWRITE_TAC[GSYM COMPLEX_ALGEBRAIC_INTEGER_EQ_INTEGRAL_ELEMENT] THEN
  REWRITE_TAC[COMPLEX_RING_CLAUSES; COMPLEX_RING_OF_INT]);;

let QBAR_EMBEDDING_INTEGRAL_MULTIPLE = prove
 (`!(L:A ring) (e:A->complex) x.
     field L /\ ring_char L = 0 /\
     algebraic_extension(subfield_generated L {},L) I /\
     ring_homomorphism(L,complex_ring) e /\ x IN ring_carrier L
     ==> ?d:int. ~(d = &0) /\
                 complex_algebraic_integer(Cx(real_of_int d) * e x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`L:A ring`; `x:A`]
    ALGEBRAIC_OVER_PRIME_SUBFIELD_INTEGRAL_MULTIPLE) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[algebraic_extension]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `d:int` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`integer_ring`; `L:A ring`; `complex_ring`;
                 `ring_of_int(L:A ring)`; `e:A->complex`;
                 `ring_mul L (ring_of_int L d) (x:A)`]
    INTEGRAL_ELEMENT_HOMOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT] THEN
  SUBGOAL_THEN `(e:A->complex) o ring_of_int L = ring_of_int complex_ring`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_INT];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM COMPLEX_ALGEBRAIC_INTEGER_EQ_INTEGRAL_ELEMENT] THEN
  SUBGOAL_THEN
   `(e:A->complex)(ring_mul L (ring_of_int L d) x) = Cx(real_of_int d) * e x`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`L:A ring`; `complex_ring`; `e:A->complex`]
      RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`ring_of_int L (d:int):A`; `x:A`]) THEN
    ASM_REWRITE_TAC[RING_OF_INT] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`L:A ring`; `complex_ring`; `e:A->complex`]
      RING_HOMOMORPHISM_RING_OF_INT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES; COMPLEX_RING_OF_INT];
    REWRITE_TAC[]]);;

let EXISTS_NE_ZERO_ISINTEGRAL_MUL_QEXPANSION_SLASH_FRICKE_COEFF = prove
 (`!N k a (Fq:complex->complex).
     ~(N = 0) /\ modular_form k (congruence_subgroup_1 N) Fq /\
     (!n. complex_algebraic_integer(Cx(&N) pow a * qcoefficient (&1) Fq n))
     ==> ?D. ~(D = 0) /\
             !n. complex_algebraic_integer
                   (Cx(&D) *
                    qcoefficient (&1)
                        (modular_slash (&k) (ring_mat2 (&0) (-- &1) (&N) (&0))
                         Fq) n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `field_extension(subfield_generated complex_ring {},
                    complex_ring) (I:complex->complex)`
  ASSUME_TAC THENL
   [REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED; FIELD_COMPLEX_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. qcoefficient (&1) Fq n IN
        {w:complex | algebraic_over
           (subfield_generated complex_ring {},complex_ring)
           I w}`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
    SUBGOAL_THEN
     `qcoefficient (&1) Fq n =
      ring_div complex_ring (Cx(&N) pow a * qcoefficient (&1) Fq n)
          (Cx(&N) pow a)`
    SUBST1_TAC THENL
     [REWRITE_TAC[COMPLEX_RING_DIV] THEN
      SUBGOAL_THEN `~(Cx(&N) pow a = Cx(&0))` MP_TAC THENL
       [ASM_REWRITE_TAC[COMPLEX_POW_EQ_0; CX_INJ; REAL_OF_NUM_EQ];
        CONV_TAC COMPLEX_FIELD];
      ALL_TAC] THEN
    MATCH_MP_TAC ALGEBRAIC_OVER_DIV THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC COMPLEX_ALGEBRAIC_INTEGER_IMP_ALGEBRAIC_OVER_PRIME THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC COMPLEX_ALGEBRAIC_INTEGER_IMP_ALGEBRAIC_OVER_PRIME THEN
      REWRITE_TAC[GSYM CX_POW; REAL_OF_NUM_POW;
                  COMPLEX_ALGEBRAIC_INTEGER_CLAUSES]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`N:num`; `k:num`;
    `{w:complex | algebraic_over
        (subfield_generated complex_ring {},complex_ring)
        I w}`;
    `Fq:complex->complex`] EXISTS_SUM_SMUL_EQ_OF_QEXPANSION_COEFF_MEM) THEN
  ASM_SIMP_TAC[SUBFIELD_OF_ALGEBRAIC_OVER] THEN
  REWRITE_TAC[IN_ELIM_THM; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`m:num`; `c:num->complex`;
    `G:num->complex->complex`; `p:num->(1->num)->int`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "Fdec"))) THEN
  X_CHOOSE_TAC `L:(real#num)ring` QBAR_SETTING_EXISTS THEN
  SUBGOAL_THEN
   `field(L:(real#num)ring) /\ ring_char L = 0 /\
    algebraic_extension(subfield_generated L {},L) I`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `qbar_setting(L:(real#num)ring)` THEN
    SIMP_TAC[QBAR_SETTING_ALGEBRAIC; ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  MP_TAC(ISPEC `L:(real#num)ring` ALGEBRAIC_CLOSURE_COMPLEX_CONJUGATION) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `qbar_setting(L:(real#num)ring)` THEN
    SIMP_TAC[QBAR_SETTING_ALGEBRAIC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `iota:real#num->complex`
    (X_CHOOSE_THEN `cj:real#num->real#num` (ASSUME_TAC o CONJUNCT1))) THEN
  SUBGOAL_THEN `ring_homomorphism(L,complex_ring) (iota:real#num->complex)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i:num. i < m
        ==> ?nn (cc:num->real#num) (g:num->complex->complex)
              (pp:num->(1->num)->int).
              (!j. j < nn
                   ==> cc j IN ring_carrier L /\
                       modular_form k (gammaH N {1}) (g j) /\
                       is_integral_qexp (g j) (pp j)) /\
              (!z. z IN upper_halfplane
                   ==> modular_slash (&k)
                       (ring_mat2 (&0) (-- &1) (&N) (&0):int^2^2)
                       ((G:num->complex->complex) i) z =
                       vsum {j:num | j < nn}
                        (\j. (iota:real#num->complex)(cc j) * g j z))`
  MP_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC EXISTS_SLASH_FRICKE_EQ_SUM_SMUL_OF_RATCAST_QEXPANSION THEN
    ASM_SIMP_TAC[ZMOD_UNIT_SUBGROUP_TRIVIAL; GAMMAH_TRIVIAL] THEN
    X_GEN_TAC `n:num` THEN EXISTS_TAC
     `real_of_int((p:num->(1->num)->int) (i:num) (\x:1. (n:num)))` THEN
    REWRITE_TAC[RATIONAL_REAL_OF_INT] THEN
    SUBGOAL_THEN `is_integral_qexp ((G:num->complex->complex) i) (p i)`
    MP_TAC THENL [ASM_SIMP_TAC[]; SIMP_TAC[IS_INTEGRAL_QEXP]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o
    REWRITE_RULE[GAMMAH_TRIVIAL; RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`nn:num->num`; `cc:num->num->real#num`;
    `g:num->num->complex->complex`; `pp:num->num->(1->num)->int`] THEN
  DISCH_THEN(LABEL_TAC "dec") THEN
  SUBGOAL_THEN
   `!i j. i < m /\ j < nn i ==> qexp1((g:num->num->complex->complex) i j)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC QEXP1_GAMMA1 THEN
    MAP_EVERY EXISTS_TAC [`k:num`; `N:num`] THEN
    USE_THEN "dec" (MP_TAC o C MATCH_MP (ASSUME `i:num < m`)) THEN
    DISCH_THEN(MP_TAC o SPEC `j:num` o CONJUNCT1) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN upper_halfplane
        ==> modular_slash (&k) (ring_mat2 (&0) (-- &1) (&N) (&0):int^2^2) Fq z
            =
            vsum {i:num | i < m}
             (\i. vsum {j:num | j < nn i}
                   (\j. ((c:num->complex) i *
                         (iota:real#num->complex)
                          ((cc:num->num->real#num) i j)) *
                        (g:num->num->complex->complex) i j z))`
  (LABEL_TAC "sl") THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `fractional_linear (ring_mat2 (&0) (-- &1) (&N) (&0):int^2^2)
        z IN
        upper_halfplane`
    ASSUME_TAC THENL
     [MATCH_MP_TAC FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE THEN
      ASM_REWRITE_TAC[INTEGER_MATRIX_DET_MAT2; REAL_MUL_LZERO; REAL_SUB_LZERO;
                      REAL_MUL_LNEG;
                      REAL_MUL_LID; REAL_NEG_NEG; REAL_OF_NUM_LT] THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[MODULAR_SLASH_NUM] THEN
    USE_THEN "Fdec" (fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `fractional_linear (ring_mat2 (&0) (-- &1) (&N) (&0):int^2^2) z
       IN
       upper_halfplane`)]) THEN
    SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG_LT] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    USE_THEN "dec" (MP_TAC o SPEC `z:complex` o CONJUNCT2 o
      C MATCH_MP (ASSUME `i:num < m`)) THEN
    ASM_REWRITE_TAC[MODULAR_SLASH_NUM] THEN DISCH_TAC THEN
    ONCE_REWRITE_TAC[COMPLEX_RING `a * (b * c):complex = b * (a * c)`] THEN
    ASM_REWRITE_TAC[] THEN
    SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG_LT; COMPLEX_MUL_ASSOC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. qcoefficient (&1)
       (modular_slash (&k) (ring_mat2 (&0) (-- &1) (&N) (&0):int^2^2) Fq)
       n =
        vsum {i:num | i < m}
         (\i. vsum {j:num | j < nn i}
               (\j. ((c:num->complex) i *
                     (iota:real#num->complex)
                      ((cc:num->num->real#num) i j)) *
                    Cx(real_of_int
                     ((pp:num->num->(1->num)->int) i j (\x:1. n)))))`
  (LABEL_TAC "cf") THENL
   [GEN_TAC THEN USE_THEN "sl" (fun th ->
      REWRITE_TAC[REWRITE_RULE[ETA_AX]
                  (MATCH_MP QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE th)]) THEN
    MP_TAC(ISPECL
     [`\i:num z:complex. vsum {j:num | j < nn i}
                           (\j. ((c:num->complex) i *
                                 (iota:real#num->complex)
                                  ((cc:num->num->real#num) i j)) *
                                (g:num->num->complex->complex) i j z)`;
      `{i:num | i < m}`] QCOEFF_VSUM1_QEXP1) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN ANTS_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN MATCH_MP_TAC QEXP1_VSUM THEN
      REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; ETA_AX] THEN ASM_SIMP_TAC[];
      DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th])] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`(g:num->num->complex->complex) i`;
      `\j. (c:num->complex) i * iota((cc:num->num->real#num) i j)`;
      `{j:num | j < nn(i:num)}`] QCOEFF_VSUM_QEXP1) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN AP_TERM_TAC THEN
    USE_THEN "dec" (MP_TAC o C MATCH_MP (ASSUME `i:num < m`)) THEN
    DISCH_THEN(MP_TAC o SPEC `j:num` o CONJUNCT1) THEN
    ASM_REWRITE_TAC[IS_INTEGRAL_QEXP] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:num->complex`; `{i:num | i < m}`]
    COMPLEX_ALGEBRAIC_INTEGER_COMMON_MULTIPLE) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC ALGEBRAIC_OVER_PRIME_COMPLEX_INTEGRAL_MULTIPLE THEN
    ASM_SIMP_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `y1:int` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`\w:complex. w`;
    `{(iota:real#num->complex)(cc i j) | i < m /\ j < (nn:num->num) i}`]
    COMPLEX_ALGEBRAIC_INTEGER_COMMON_MULTIPLE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`\i:num j:num. (iota:real#num->complex)
                        ((cc:num->num->real#num) i j)`;
                     `{i:num | i < m}`; `\i:num. {j:num | j < nn i}`]
        FINITE_PRODUCT_DEPENDENT) THEN
      REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM];
      REWRITE_TAC[IN_ELIM_THM; LEFT_IMP_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC [`w:complex`; `i:num`; `j:num`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC) THEN
      MATCH_MP_TAC QBAR_EMBEDDING_INTEGRAL_MULTIPLE THEN
      EXISTS_TAC `L:(real#num)ring` THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "dec" (MP_TAC o C MATCH_MP (ASSUME `i:num < m`)) THEN
      DISCH_THEN(MP_TAC o SPEC `j:num` o CONJUNCT1) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `y2:int`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "y2p") o
       REWRITE_RULE[IN_ELIM_THM]))] THEN
  EXISTS_TAC `num_of_int((y1 * y2) * (y1 * y2))` THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
    SIMP_TAC[INT_OF_NUM_OF_INT; INT_LE_SQUARE] THEN
    ASM_REWRITE_TAC[INT_ENTIRE];
    ALL_TAC] THEN
  X_GEN_TAC `n:num` THEN USE_THEN "cf" (fun th -> REWRITE_TAC[th]) THEN
  SUBGOAL_THEN
   `&(num_of_int((y1 * y2) * (y1 * y2))) =
    real_of_int(y1 * y2) * real_of_int(y1 * y2)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM int_mul_th] THEN
    MP_TAC(SPEC `(y1 * y2) * (y1 * y2):int` INT_OF_NUM_OF_INT) THEN
    REWRITE_TAC[INT_LE_SQUARE] THEN
    DISCH_THEN(MP_TAC o AP_TERM `real_of_int`) THEN
    REWRITE_TAC[int_of_num_th];
    ALL_TAC] THEN
  REWRITE_TAC[CX_MUL; GSYM COMPLEX_MUL_ASSOC] THEN
  MATCH_MP_TAC(CONJUNCT2(CONJUNCT2(CONJUNCT2
    COMPLEX_ALGEBRAIC_INTEGER_CLAUSES))) THEN
  REWRITE_TAC[COMPLEX_ALGEBRAIC_INTEGER_CLAUSES] THEN
  SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG_LT] THEN
  MATCH_MP_TAC COMPLEX_ALGEBRAIC_INTEGER_VSUM THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC COMPLEX_ALGEBRAIC_INTEGER_VSUM THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC(MESON[]
   `!x y. x = y /\ complex_algebraic_integer y
          ==> complex_algebraic_integer x`) THEN
  EXISTS_TAC
   `(Cx(real_of_int y1) * (c:num->complex) i) *
    ((Cx(real_of_int y2) * (iota:real#num->complex)(cc i j)) *
     Cx(real_of_int((pp:num->num->(1->num)->int) (i:num) (j:num)
                     (\x:1. (n:num)))))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[int_mul_th; CX_MUL] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MATCH_MP_TAC(CONJUNCT2(CONJUNCT2(CONJUNCT2
    COMPLEX_ALGEBRAIC_INTEGER_CLAUSES))) THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC(CONJUNCT2(CONJUNCT2(CONJUNCT2
    COMPLEX_ALGEBRAIC_INTEGER_CLAUSES))) THEN
  REWRITE_TAC[COMPLEX_ALGEBRAIC_INTEGER_CLAUSES] THEN
  USE_THEN "y2p" MATCH_MP_TAC THEN
  MAP_EVERY EXISTS_TAC [`i:num`; `j:num`] THEN ASM_REWRITE_TAC[]);;

the_interface := mf_frickedenom_saved_interface;;
