(* ========================================================================= *)
(* The period lattice of Gamma0(N) is free of rank 2 over the Hecke algebra  *)
(* up to a nonzero multiple: there are lattice elements v, w and d <> 0      *)
(* such that d . x = s v + t w for Hecke operators s, t and every lattice    *)
(* element x, and s v + t w = 0 only when s and t act as zero on the         *)
(* lattice. As in FLT/cohperiodlattice.ml: the period lattice group is       *)
(* gamma0_period_lattice_group N, the Hecke algebra is gamma0_hecke_algebra  *)
(* N {}, its action is gamma0_period_lattice_hecke_end N and d . x is        *)
(* group_pow. The route: real bases of the Hecke algebra and of S_2 give     *)
(* an integral basis B of 2 * fdim S_2 periods, integer Hecke matrices,      *)
(* and a nonzero integer determinant (Cramer) for the pair (v, w).           *)
(* ========================================================================= *)
(* Pruned for this repository: 19 of the 21 theorems of this file are kept.  *)

let modcurve_periodlatticefree_saved_interface = !the_interface;;

type_invention_error := false;;

needs "Library/products.ml";;
needs "Library/floor.ml";;
needs "Library/wo.ml";;
needs "Library/card.ml";;
needs "Multivariate/misc.ml";;
needs "Library/iter.ml";;
needs "Multivariate/metric.ml";;
needs "Library/frag.ml";;
needs "Library/prime.ml";;
needs "Library/grouptheory.ml";;
needs "Multivariate/homology.ml";;
needs "Library/matroids.ml";;
needs "Multivariate/vectors.ml";;
needs "Library/permutations.ml";;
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
needs "Library/binomial.ml";;
needs "Multivariate/realanalysis.ml";;
needs "Multivariate/moretop.ml";;
needs "Multivariate/cauchy.ml";;
needs "Multivariate/gamma.ml";;
needs "Library/agm.ml";;
needs "Library/pocklington.ml";;
needs "Library/multiplicative.ml";;
needs "Examples/mangoldt.ml";;
needs "100/dirichlet.ml";;
needs "Library/ringtheory.ml";;
needs "Library/ring_det.ml";;
needs "Library/fieldtheory.ml";;
needs "ANT/integral.ml";;
needs "ANT/ideal_arith.ml";;
needs "ANT/algmisc.ml";;
needs "ANT/dedekind.ml";;
needs "ANT/dedekind_struct.ml";;
needs "ANT/dedekind_local.ml";;
needs "ANT/dedekind_valuation.ml";;
needs "ANT/valuation_ring.ml";;
needs "Multivariate/complex_ring.ml";;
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
needs "Library/symmetric_group.ml";;
needs "Library/ring_groups.ml";;
needs "Library/modules.ml";;
needs "Library/matrix_groups.ml";;
needs "Library/vectorspaces.ml";;
needs "Library/pidmodules.ml";;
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
needs "100/perfect.ml";;
needs "Library/integer.ml";;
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
needs "Multivariate/lpspaces.ml";;
needs "100/fourier.ml";;
needs "100/sqrt.ml";;
needs "100/green.ml";;
needs "FLT/modcurve_periodbasis.ml";;
needs "FLT/cohperiodlattice.ml";;
prioritize_int();;
needs "FLT/mf_heckealgkring.ml";;
prioritize_int();;
needs "FLT/mf_heckespandual.ml";;
needs "FLT/mf_heckespanzero.ml";;
needs "FLT/mf_heckeintegral.ml";;
needs "FLT/mf_heckecoh.ml";;
needs "FLT/mf_heckeduality.ml";;
prioritize_real();;
needs "FLT/mf_intstructtwo.ml";;
needs "FLT/mf_heckeratbasis.ml";;
needs "FLT/matrixadjoinint.ml";;

type_invention_error := true;;

prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* An additive and C-homogeneous functional on weight-2 cusp forms for       *)
(* Gamma0(N) commutes with finite linear combinations of cusp forms.         *)
(* ------------------------------------------------------------------------- *)

let CUSP_FORM_FUNCTIONAL_VSUM_COMB = prove
 (`!N (lam:(complex->complex)->complex) (K:(complex->complex)->bool) x.
     (!f g a. cusp_form 2 (congruence_subgroup_0 N) f /\
      cusp_form 2 (congruence_subgroup_0 N) g
              ==> lam(\z. f z + g z) = lam f + lam g /\
                  lam(\z. a * f z) = a * lam f) /\
     FINITE K /\ (!b. b IN K ==> cusp_form 2 (congruence_subgroup_0 N) b)
     ==> cusp_form 2 (congruence_subgroup_0 N) (\z. vsum K (\b. x b * b z)) /\
         lam (\z. vsum K (\b. x b * b z)) = vsum K (\b. x b * lam b)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "lin") MP_TAC) THEN
  REWRITE_TAC[IMP_CONJ] THEN
  SPEC_TAC(`K:(complex->complex)->bool`,`K:(complex->complex)->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[VSUM_CLAUSES; COMPLEX_VEC_0] THEN CONJ_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `cusp_form 2 (congruence_subgroup_0 N) (\z:complex. Cx(&0))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`N:num`; `2:num`] FSPACE_CUSP_GAMMA0) THEN
      SIMP_TAC[fspace; IN_ELIM_THM];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "lin" (MP_TAC o SPECL
      [`\z:complex. Cx(&0)`; `\z:complex. Cx(&0)`; `Cx(&0)`]) THEN
    REWRITE_TAC[COMPLEX_MUL_LZERO;
      ASSUME `cusp_form 2 (congruence_subgroup_0 N) (\z:complex. Cx(&0))`] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:complex->complex`; `K:(complex->complex)->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN
  REMOVE_THEN "ih" (MP_TAC o C MP
    (ASSUME `!b:complex->complex. b IN K
     ==> cusp_form 2 (congruence_subgroup_0 N) b`)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "eq")) THEN
  SIMP_TAC[VSUM_CLAUSES; ASSUME `FINITE(K:(complex->complex)->bool)`;
           ASSUME `~((a:complex->complex) IN K)`] THEN
  SUBGOAL_THEN `cusp_form 2 (congruence_subgroup_0 N)
      (\z. (x:(complex->complex)->complex) a
                                             * a z)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CUSP_FORM_CMUL THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`2:num`; `congruence_subgroup_0 N`;
      `\z. (x:(complex->complex)->complex) a * a z`;
      `\z. vsum K (\b. (x:(complex->complex)->complex) b * b z)`]
      CUSP_FORM_ADD) THEN
    BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "lin" (MP_TAC o SPECL
    [`\z. (x:(complex->complex)->complex) a * a z`;
     `\z. vsum K (\b. (x:(complex->complex)->complex) b * b z)`;
     `Cx(&0)`]) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  BETA_TAC THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  REMOVE_THEN "eq" SUBST1_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  USE_THEN "lin" (MP_TAC o SPECL
    [`a:complex->complex`; `a:complex->complex`;
     `(x:(complex->complex)->complex) a`]) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(ACCEPT_TAC o CONJUNCT2));;

(* ------------------------------------------------------------------------- *)
(* Every Hecke operator acts on an integral basis B of the period lattice    *)
(* by an integer matrix.                                                     *)
(* ------------------------------------------------------------------------- *)

let GAMMA0_PERIOD_BASIS_HECKE_INTEGER_MATRIX = prove
 (`!N (B:((complex->complex)->complex)->bool) t.
     ~(N = 0) /\ FINITE B /\ B SUBSET gamma0_period_lattice N /\
     (!x. x IN gamma0_period_lattice N
          ==> ?c:((complex->complex)->complex)->int.
                !f. cusp_form 2 (congruence_subgroup_0 N) f
                    ==> x f = vsum B (\b. Cx(real_of_int(c b)) * b f)) /\
     t IN ring_carrier(gamma0_hecke_algebra N {})
     ==> ?m:((complex->complex)->complex)->((complex->complex)->complex)->int.
           (!b f. b IN B /\ cusp_form 2 (congruence_subgroup_0 N) f
                  ==> b (t f) =
                      vsum B (\b'. Cx(real_of_int(m b b')) * b' f)) /\
           (!lam c f.
               (!g. cusp_form 2 (congruence_subgroup_0 N) g
                    ==> lam g = vsum B (\b. Cx(c b) * b g)) /\
               cusp_form 2 (congruence_subgroup_0 N) f
               ==> lam (t f) =
                   vsum B (\b'. Cx(sum B (\b. c b * real_of_int(m b b'))) *
                                b' f))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "coords")
     ASSUME_TAC)))) THEN
  SUBGOAL_THEN
   `!b. ?mb:((complex->complex)->complex)->int.
        b IN B
        ==> !f. cusp_form 2 (congruence_subgroup_0 N) f
                ==> b (t f) = vsum B (\b'. Cx(real_of_int(mb b')) * b' f)`
  MP_TAC THENL
   [X_GEN_TAC `b:(complex->complex)->complex` THEN
    REWRITE_TAC[RIGHT_EXISTS_IMP_THM] THEN DISCH_TAC THEN
    USE_THEN "coords" (MP_TAC o SPEC
     `\f:complex->complex. (b:(complex->complex)->complex) (t f)`) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC GAMMA0_PERIOD_LATTICE_HECKE_ALGEBRA_STABLE THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(b:(complex->complex)->complex) IN B` THEN
      UNDISCH_TAC `B SUBSET gamma0_period_lattice N` THEN SET_TAC[];
      REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `m:((complex->complex)->complex)->((complex->complex)->complex)->int`
   (LABEL_TAC "m")) THEN
  EXISTS_TAC
   `m:((complex->complex)->complex)->((complex->complex)->complex)->int` THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN USE_THEN "m" (fun th -> MATCH_MP_TAC(MATCH_MP th
      (ASSUME `(b:(complex->complex)->complex) IN B`))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
   [`lam:(complex->complex)->complex`;
    `c:((complex->complex)->complex)->real`; `f:complex->complex`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "lam") ASSUME_TAC) THEN
  SUBGOAL_THEN
   `cusp_form 2 (congruence_subgroup_0 N)
       ((t:(complex->complex)->complex->complex) f)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GAMMA0_HECKE_ALGEBRAK_CUSP THEN
    EXISTS_TAC `{}:num->bool` THEN
    ASM_REWRITE_TAC[GAMMA0_HECKE_ALGEBRAK_TWO; ARITH];
    ALL_TAC] THEN
  USE_THEN "lam" (fun th -> REWRITE_TAC[MATCH_MP th
    (ASSUME `cusp_form 2 (congruence_subgroup_0 N)
             ((t:(complex->complex)->complex->complex) f)`)])
  THEN
  TRANS_TAC EQ_TRANS
   `vsum B (\b:(complex->complex)->complex. Cx(c b) *
      vsum B (\b'. Cx(real_of_int(m b b')) * b' (f:complex->complex)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `b:(complex->complex)->complex` THEN
    DISCH_TAC THEN BETA_TAC THEN AP_TERM_TAC THEN
    USE_THEN "m" (fun th -> MATCH_MP_TAC(MATCH_MP th
      (ASSUME `(b:(complex->complex)->complex) IN B`))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SIMP_TAC[GSYM VSUM_COMPLEX_LMUL;
           ASSUME `FINITE(B:((complex->complex)->complex)->bool)`] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) VSUM_SWAP o lhand o snd) THEN
  REWRITE_TAC[ASSUME `FINITE(B:((complex->complex)->complex)->bool)`] THEN
  DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC VSUM_EQ THEN
  X_GEN_TAC `b':(complex->complex)->complex` THEN DISCH_TAC THEN BETA_TAC THEN
  REWRITE_TAC[COMPLEX_MUL_ASSOC; GSYM CX_MUL] THEN
  SIMP_TAC[VSUM_COMPLEX_RMUL; VSUM_CX;
           ASSUME `FINITE(B:((complex->complex)->complex)->bool)`]);;

(* ------------------------------------------------------------------------- *)
(* S_2(Gamma0(N)) has a finite basis on which the Hecke operators act        *)
(* with rational matrices.                                                   *)
(* ------------------------------------------------------------------------- *)

let GAMMA0_EXISTS_BASIS_HECKE_ALGEBRA_RATIONAL = prove
 (`!N. ~(N = 0)
       ==> ?B. FINITE B /\
           (!f. f IN B ==> cusp_form 2 (congruence_subgroup_0 N) f) /\
               (!c.
                (!z. z IN upper_halfplane ==> vsum B (\f. c f * f z) = Cx(&0))
                    ==> !f. f IN B ==> c f = Cx(&0)) /\
               (!g. cusp_form 2 (congruence_subgroup_0 N) g
                    ==> ?c. !z. z IN upper_halfplane
                        ==> g z = vsum B (\f. c f * f z)) /\
               (!t f. t IN ring_carrier(gamma0_hecke_algebra N {}) /\ f IN B
                      ==> ?c:(complex->complex)->real.
                            (!h. h IN B ==> rational(c h)) /\
                            !z. z IN upper_halfplane
                                ==> t f z = vsum B (\h. Cx(c h) * h z))`,
  X_GEN_TAC `N:num` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GAMMA0_EXISTS_BASIS_HECKE_RATIONAL) THEN
  DISCH_THEN(X_CHOOSE_THEN `B:(complex->complex)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "ind") (CONJUNCTS_THEN2 (LABEL_TAC "span")
       (CONJUNCTS_THEN2 (LABEL_TAC "hk") (LABEL_TAC "up"))))))) THEN
  EXISTS_TAC `B:(complex->complex)->bool` THEN ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "ind" (K ALL_TAC) THEN REMOVE_THEN "span" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `!c:(complex->complex)->complex.
      (!h. h IN B ==> ?r. rational r /\ c h = Cx r)
      ==> (!h. h IN B ==> rational(Re(c h))) /\
          (!z:complex. vsum B (\h. Cx(Re(c h)) * h z) =
                       vsum B (\h. c h * h z))`
  (LABEL_TAC "re") THENL
   [GEN_TAC THEN DISCH_THEN(LABEL_TAC "cr") THEN CONJ_TAC THENL
     [X_GEN_TAC `h:complex->complex` THEN DISCH_TAC THEN
      USE_THEN "cr" (MP_TAC o SPEC `h:complex->complex`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[RE_CX];
      X_GEN_TAC `z:complex` THEN MATCH_MP_TAC VSUM_EQ THEN
      X_GEN_TAC `h:complex->complex` THEN DISCH_TAC THEN BETA_TAC THEN
      USE_THEN "cr" (MP_TAC o SPEC `h:complex->complex`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[RE_CX]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. gamma0_hecke_algebra_ops N {} s
        ==> !f. f IN B
                ==> ?c:(complex->complex)->real.
                      (!h. h IN B ==> rational(c h)) /\
                      !z. z IN upper_halfplane
                          ==> s f z = vsum B (\h. Cx(c h) * h z)`
  (LABEL_TAC "inv") THENL
   [MATCH_MP_TAC(derive_strong_induction
     (gamma0_hecke_algebra_ops_RULES,gamma0_hecke_algebra_ops_INDUCT)) THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN
      EXISTS_TAC
       `\h:complex->complex. if h = (f:complex->complex) then &1:real else &0`
      THEN
      BETA_TAC THEN CONJ_TAC THENL
       [GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THEN
        REWRITE_TAC[RATIONAL_NUM];
        X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
        TRANS_TAC EQ_TRANS
         `vsum B (\h:complex->complex. if h = f then (f:complex->complex) z
                                      else vec 0)` THEN
        CONJ_TAC THENL
         [ASM_REWRITE_TAC[VSUM_DELTA];
          MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `h:complex->complex` THEN
          DISCH_TAC THEN BETA_TAC THEN COND_CASES_TAC THEN
          ASM_REWRITE_TAC[COMPLEX_MUL_LID; COMPLEX_MUL_LZERO;
                          COMPLEX_VEC_0]]];
      X_GEN_TAC `l:num` THEN REWRITE_TAC[NOT_IN_EMPTY] THEN STRIP_TAC THEN
      X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN
      USE_THEN "hk" (MP_TAC o SPECL [`l:num`; `f:complex->complex`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `c:(complex->complex)->complex`
        (CONJUNCTS_THEN2 (LABEL_TAC "cr") (LABEL_TAC "ce"))) THEN
      EXISTS_TAC `\h:complex->complex. Re(c h)` THEN BETA_TAC THEN
      REMOVE_THEN "cr" (fun th -> USE_THEN "re" (MP_TAC o C MATCH_MP th)) THEN
      DISCH_THEN(fun th -> CONJ_TAC THENL
       [ACCEPT_TAC(CONJUNCT1 th);
        REWRITE_TAC[CONJUNCT2 th] THEN USE_THEN "ce" ACCEPT_TAC]);
      X_GEN_TAC `q:num` THEN REWRITE_TAC[NOT_IN_EMPTY] THEN STRIP_TAC THEN
      X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN
      USE_THEN "up" (MP_TAC o SPECL [`q:num`; `f:complex->complex`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `c:(complex->complex)->complex`
        (CONJUNCTS_THEN2 (LABEL_TAC "cr") (LABEL_TAC "ce"))) THEN
      EXISTS_TAC `\h:complex->complex. Re(c h)` THEN BETA_TAC THEN
      REMOVE_THEN "cr" (fun th -> USE_THEN "re" (MP_TAC o C MATCH_MP th)) THEN
      DISCH_THEN(fun th -> CONJ_TAC THENL
       [ACCEPT_TAC(CONJUNCT1 th);
        REWRITE_TAC[CONJUNCT2 th] THEN USE_THEN "ce" ACCEPT_TAC]);
      MAP_EVERY X_GEN_TAC
       [`s1:(complex->complex)->complex->complex`;
        `s2:(complex->complex)->complex->complex`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
        (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "p1"))
        (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "p2"))) THEN
      X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN
      REMOVE_THEN "p1" (MP_TAC o SPEC `f:complex->complex`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `c1:(complex->complex)->real`
        (CONJUNCTS_THEN2 (LABEL_TAC "r1") (LABEL_TAC "e1"))) THEN
      REMOVE_THEN "p2" (MP_TAC o SPEC `f:complex->complex`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `c2:(complex->complex)->real`
        (CONJUNCTS_THEN2 (LABEL_TAC "r2") (LABEL_TAC "e2"))) THEN
      EXISTS_TAC `\h:complex->complex.
         (c1:(complex->complex)->real) h - (c2:(complex->complex)->real) h`
      THEN BETA_TAC THEN
      CONJ_TAC THENL
       [X_GEN_TAC `h:complex->complex` THEN DISCH_TAC THEN
        MATCH_MP_TAC RATIONAL_SUB THEN CONJ_TAC THENL
         [USE_THEN "r1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          USE_THEN "r2" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
        X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
        USE_THEN "e1" (fun th -> REWRITE_TAC[MATCH_MP th
          (ASSUME `(z:complex) IN upper_halfplane`)]) THEN
        USE_THEN "e2" (fun th -> REWRITE_TAC[MATCH_MP th
          (ASSUME `(z:complex) IN upper_halfplane`)]) THEN
        SIMP_TAC[CX_SUB; COMPLEX_SUB_RDISTRIB; VSUM_SUB;
                 ASSUME `FINITE(B:(complex->complex)->bool)`]];
      MAP_EVERY X_GEN_TAC
       [`s1:(complex->complex)->complex->complex`;
        `s2:(complex->complex)->complex->complex`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
        (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "p1"))
        (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "p2"))) THEN
      X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN
      REMOVE_THEN "p2" (MP_TAC o SPEC `f:complex->complex`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `c2:(complex->complex)->real`
        (CONJUNCTS_THEN2 (LABEL_TAC "r2") (LABEL_TAC "e2"))) THEN
      REMOVE_THEN "p1"
        (MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
      DISCH_THEN(X_CHOOSE_THEN
        `C:(complex->complex)->(complex->complex)->real` (LABEL_TAC "p1")) THEN
      SUBGOAL_THEN `heckeops N (s1:(complex->complex)->complex->complex)`
       ASSUME_TAC THENL
       [MATCH_MP_TAC GAMMA0_HECKE_ALGEBRA_OPS_HECKEOPS THEN
        EXISTS_TAC `{}:num->bool` THEN FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      EXISTS_TAC
       `\h':complex->complex.
          sum (B:(complex->complex)->bool)
           (\h. (c2:(complex->complex)->real) h *
                (C:(complex->complex)->(complex->complex)->real) h h')` THEN
      BETA_TAC THEN CONJ_TAC THENL
       [X_GEN_TAC `h':complex->complex` THEN DISCH_TAC THEN
        MATCH_MP_TAC RATIONAL_SUM THEN
        X_GEN_TAC `h:complex->complex` THEN DISCH_TAC THEN BETA_TAC THEN
        MATCH_MP_TAC RATIONAL_MUL THEN CONJ_TAC THENL
         [USE_THEN "r2" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          USE_THEN "p1" (MP_TAC o SPEC `h:complex->complex`) THEN
          ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
          DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
          FIRST_ASSUM ACCEPT_TAC];
        X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
        TRANS_TAC EQ_TRANS
         `(s1:(complex->complex)->complex->complex)
          (\w. vsum B (\h. Cx(c2 h) * h w)) z` THEN
        CONJ_TAC THENL
         [MP_TAC(ISPECL [`N:num`; `s1:(complex->complex)->complex->complex`]
            HECKEOPS_UHP_EQ) THEN
          ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
          DISCH_THEN MATCH_MP_TAC THEN BETA_TAC THEN CONJ_TAC THENL
           [USE_THEN "e2" ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
          ALL_TAC] THEN
        MP_TAC(ISPEC `B:(complex->complex)->bool` (MATCH_MP HECKEOPS_VSUM
          (ASSUME `heckeops N (s1:(complex->complex)->complex->complex)`))) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        DISCH_THEN(MP_TAC o SPECL
         [`\h:complex->complex. Cx(c2 h)`; `\h:complex->complex. h`;
          `z:complex`]) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        BETA_TAC THEN DISCH_THEN SUBST1_TAC THEN
        TRANS_TAC EQ_TRANS
         `vsum B (\h:complex->complex.
             Cx(c2 h) * vsum B (\h'. Cx(C h h') * h' (z:complex)))` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `h:complex->complex` THEN
          DISCH_TAC THEN BETA_TAC THEN AP_TERM_TAC THEN
          USE_THEN "p1" (MP_TAC o SPEC `h:complex->complex`) THEN
          ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
          DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN FIRST_ASSUM ACCEPT_TAC;
          SIMP_TAC[VSUM_SWAP_CMUL_HECKEALGK;
                   ASSUME `FINITE(B:(complex->complex)->bool)`] THEN
          REWRITE_TAC[GSYM CX_MUL; VSUM_CX]]]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
   [`t:(complex->complex)->complex->complex`; `f:complex->complex`] THEN
  REWRITE_TAC[GAMMA0_HECKE_ALGEBRA_CLAUSES; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `s:(complex->complex)->complex->complex`
     STRIP_ASSUME_TAC) ASSUME_TAC) THEN
  USE_THEN "inv" (MP_TAC o SPEC `s:(complex->complex)->complex->complex`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `f:complex->complex`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:(complex->complex)->real`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ce"))) THEN
  EXISTS_TAC `c:(complex->complex)->real` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN `cusp_form 2 (congruence_subgroup_0 N) (f:complex->complex)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o check (is_forall o concl)) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[heckerest] THEN BETA_TAC THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "ce" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* A real combination of the functionals f -> a_1(t f), ii * a_1(t f)        *)
(* that vanishes on S_2 gives the zero combination of the operators.         *)
(* ------------------------------------------------------------------------- *)

let CUSP_FORM_HECKE_REAL_COMB_QCOEFF_ONE_EQ_ZERO = prove
 (`!N (s:((complex->complex)->complex->complex)->bool) x y.
        ~(N = 0) /\ FINITE s /\
        s SUBSET ring_carrier(gamma0_hecke_algebra N {}) /\
        (!f. cusp_form 2 (congruence_subgroup_0 N) f
             ==> vsum s (\t. Cx(x t) * qcoefficient (&1) (t f) 1 +
                             Cx(y t) * (ii * qcoefficient (&1) (t f) 1)) =
                 Cx(&0))
        ==> !f z. cusp_form 2 (congruence_subgroup_0 N) f /\
            z IN upper_halfplane
                  ==> vsum s (\t. Cx(x t) * t f z) = Cx(&0) /\
                      vsum s (\t. Cx(y t) * t f z) = Cx(&0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "a1")))) THEN
  SUBGOAL_THEN
   `!t:(complex->complex)->complex->complex.
      t IN s ==> t IN ring_carrier(gamma0_hecke_algebra N {}) /\
                 t IN ring_carrier(gamma0_hecke_algebrak N 2 {})`
  (LABEL_TAC "sH") THENL
   [REWRITE_TAC[GAMMA0_HECKE_ALGEBRAK_TWO] THEN
    UNDISCH_TAC
     `(s:((complex->complex)->complex->complex)->bool) SUBSET
      ring_carrier(gamma0_hecke_algebra N {})` THEN
    REWRITE_TAC[SUBSET] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f z. cusp_form 2 (congruence_subgroup_0 N) f /\ z IN upper_halfplane
          ==> vsum (s:((complex->complex)->complex->complex)->bool)
                (\t. (Cx(x t) + ii * Cx(y t)) * t f z) = Cx(&0)`
  (LABEL_TAC "u") THENL
   [MP_TAC(ISPECL
     [`N:num`;
      `\f:complex->complex. \z:complex.
         vsum s (\t:(complex->complex)->complex->complex.
                   (Cx(x t) + ii * Cx(y t)) * t f z)`]
  CUSP_FORM_EQ_ZERO_OF_MEM_SPAN_HECKE_ALGEBRA_OF_FORALL_QCOEFF_ONE_EQ_ZERO) THEN
    BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MAP_EVERY EXISTS_TAC
       [`s:((complex->complex)->complex->complex)->bool`;
        `\t:(complex->complex)->complex->complex. Cx(x t) + ii * Cx(y t)`] THEN
      BETA_TAC THEN ASM_REWRITE_TAC[GAMMA0_HECKE_ALGEBRAK_TWO];
      X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`N:num`; `s:((complex->complex)->complex->complex)->bool`;
        `\t:(complex->complex)->complex->complex. Cx(x t) + ii * Cx(y t)`;
        `f:complex->complex`;
        `\z:complex. vsum s (\t:(complex->complex)->complex->complex.
                       (Cx(x t) + ii * Cx(y t)) * t f z)`] QH_QONE_COMB) THEN
      BETA_TAC THEN ANTS_TAC THENL
       [ASM_REWRITE_TAC[GAMMA0_HECKE_ALGEBRAK_TWO]; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN
      USE_THEN "a1" (MP_TAC o SPEC `f:complex->complex`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC VSUM_EQ THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
      CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  MP_TAC(SPEC `N:num` GAMMA0_EXISTS_BASIS_HECKE_ALGEBRA_RATIONAL) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:(complex->complex)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "Bc")
     (CONJUNCTS_THEN2 (LABEL_TAC "ind") (CONJUNCTS_THEN2 (LABEL_TAC "span")
       (MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])))))) THEN
  DISCH_THEN(X_CHOOSE_THEN
    `m:((complex->complex)->complex->complex)->(complex->complex)->
       (complex->complex)->real` (LABEL_TAC "mm")) THEN
  SUBGOAL_THEN
   `!b h. b IN (B:(complex->complex)->bool) /\ h IN B
          ==> sum (s:((complex->complex)->complex->complex)->bool)
                (\t. x t * m t b h) = &0 /\
              sum s (\t. y t * m t b h) = &0`
  (LABEL_TAC "xy0") THENL
   [MAP_EVERY X_GEN_TAC [`b:complex->complex`; `h:complex->complex`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `!z. z IN upper_halfplane
          ==> vsum B (\k:complex->complex.
                vsum (s:((complex->complex)->complex->complex)->bool)
                  (\t. (Cx(x t) + ii * Cx(y t)) *
                       Cx(m t (b:complex->complex) k)) * k z) =
              Cx(&0)`
    MP_TAC THENL
     [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      USE_THEN "u" (MP_TAC o SPECL [`b:complex->complex`; `z:complex`]) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [USE_THEN "Bc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          FIRST_ASSUM ACCEPT_TAC];
        ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      SIMP_TAC[GSYM VSUM_SWAP_CMUL_HECKEALGK;
               ASSUME `FINITE(s:((complex->complex)->complex->complex)->bool)`;
               ASSUME `FINITE(B:(complex->complex)->bool)`] THEN
      MATCH_MP_TAC VSUM_EQ THEN
      X_GEN_TAC `t:(complex->complex)->complex->complex` THEN DISCH_TAC THEN
      BETA_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
      USE_THEN "mm" (MP_TAC o SPECL
        [`t:(complex->complex)->complex->complex`; `b:complex->complex`]) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [USE_THEN "sH" (fun th -> ACCEPT_TAC(CONJUNCT1(MATCH_MP th
            (ASSUME `(t:(complex->complex)->complex->complex) IN s`))));
          FIRST_ASSUM ACCEPT_TAC];
        ALL_TAC] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    DISCH_THEN(fun th -> USE_THEN "ind"
      (MP_TAC o SPEC `h:complex->complex` o BETA_RULE o C MATCH_MP th)) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `vsum (s:((complex->complex)->complex->complex)->bool)
        (\t. (Cx(x t) + ii * Cx(y t)) *
              Cx(m t (b:complex->complex) (h:complex->complex))) =
      Cx(sum s (\t. x t * m t b h)) + ii * Cx(sum s (\t. y t * m t b h))`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM VSUM_CX] THEN
      SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; GSYM VSUM_ADD;
               ASSUME `FINITE(s:((complex->complex)->complex->complex)->bool)`]
      THEN MATCH_MP_TAC VSUM_EQ THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
      REWRITE_TAC[CX_MUL] THEN CONV_TAC COMPLEX_RING;
      REWRITE_TAC[COMPLEX_EQ; RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_II;
                  IM_MUL_II] THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w:((complex->complex)->complex->complex)->real.
      (!b h. b IN (B:(complex->complex)->bool) /\ h IN B
             ==> sum (s:((complex->complex)->complex->complex)->bool)
                   (\t. w t * m t b h) = &0)
      ==> !f z. cusp_form 2 (congruence_subgroup_0 N) f /\ z IN upper_halfplane
                ==> vsum s (\t. Cx(w t) * t f z) = Cx(&0)`
  (LABEL_TAC "cl") THENL
   [X_GEN_TAC `w:((complex->complex)->complex->complex)->real` THEN
    DISCH_THEN(LABEL_TAC "w0") THEN
    SUBGOAL_THEN
     `!b z. b IN B /\ z IN upper_halfplane
            ==> vsum (s:((complex->complex)->complex->complex)->bool)
                  (\t. Cx(w t) * t b z) = Cx(&0)`
    (LABEL_TAC "wb") THENL
     [MAP_EVERY X_GEN_TAC [`b:complex->complex`; `z:complex`] THEN
      STRIP_TAC THEN
      TRANS_TAC EQ_TRANS
       `vsum (s:((complex->complex)->complex->complex)->bool)
          (\t. Cx(w t) * vsum B (\k:complex->complex.
                 Cx(m t (b:complex->complex) k) * k (z:complex)))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC VSUM_EQ THEN
        X_GEN_TAC `t:(complex->complex)->complex->complex` THEN DISCH_TAC THEN
        BETA_TAC THEN AP_TERM_TAC THEN
        USE_THEN "mm" (MP_TAC o SPECL
          [`t:(complex->complex)->complex->complex`; `b:complex->complex`]) THEN
        ANTS_TAC THENL
         [CONJ_TAC THENL
           [USE_THEN "sH" (fun th -> ACCEPT_TAC(CONJUNCT1(MATCH_MP th
              (ASSUME `(t:(complex->complex)->complex->complex) IN s`))));
            FIRST_ASSUM ACCEPT_TAC];
          ALL_TAC] THEN
        DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN FIRST_ASSUM ACCEPT_TAC;
        SIMP_TAC[VSUM_SWAP_CMUL_HECKEALGK;
               ASSUME `FINITE(s:((complex->complex)->complex->complex)->bool)`;
                 ASSUME `FINITE(B:(complex->complex)->bool)`] THEN
        REWRITE_TAC[GSYM CX_MUL; VSUM_CX; GSYM COMPLEX_VEC_0] THEN
        MATCH_MP_TAC VSUM_EQ_0 THEN X_GEN_TAC `k:complex->complex` THEN
        DISCH_TAC THEN BETA_TAC THEN
        USE_THEN "w0" (fun th -> REWRITE_TAC[MATCH_MP th
          (CONJ (ASSUME `(b:complex->complex) IN B`)
                (ASSUME `(k:complex->complex) IN B`))]) THEN
        REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0]];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`f:complex->complex`; `z:complex`] THEN STRIP_TAC THEN
    USE_THEN "span" (MP_TAC o SPEC `f:complex->complex`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:(complex->complex)->complex`
      (LABEL_TAC "fc")) THEN
    TRANS_TAC EQ_TRANS
     `vsum (s:((complex->complex)->complex->complex)->bool)
        (\t. Cx(w t) * vsum B (\k:complex->complex.
               c k * t k (z:complex)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN
      X_GEN_TAC `t:(complex->complex)->complex->complex` THEN DISCH_TAC THEN
      BETA_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC QH_HECKE_VSUM_UHP THEN
      EXISTS_TAC `N:num` THEN CONJ_TAC THENL
       [USE_THEN "sH" (fun th -> ACCEPT_TAC(CONJUNCT2(MATCH_MP th
          (ASSUME `(t:(complex->complex)->complex->complex) IN s`))));
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SIMP_TAC[GSYM VSUM_COMPLEX_LMUL;
             ASSUME `FINITE(s:((complex->complex)->complex->complex)->bool)`;
             ASSUME `FINITE(B:(complex->complex)->bool)`] THEN
    MP_TAC(ISPECL
     [`\t:(complex->complex)->complex->complex. \k:complex->complex.
         Cx(w t) * c k * t k (z:complex)`;
      `s:((complex->complex)->complex->complex)->bool`;
      `B:(complex->complex)->bool`] VSUM_SWAP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    BETA_TAC THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
    X_GEN_TAC `k:complex->complex` THEN DISCH_TAC THEN BETA_TAC THEN
    TRANS_TAC EQ_TRANS
     `c (k:complex->complex) *
      vsum (s:((complex->complex)->complex->complex)->bool)
        (\t. Cx(w t) * t k (z:complex))` THEN
    CONJ_TAC THENL
     [SIMP_TAC[GSYM VSUM_COMPLEX_LMUL;
               ASSUME `FINITE(s:((complex->complex)->complex->complex)->bool)`]
      THEN MATCH_MP_TAC VSUM_EQ THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
      CONV_TAC COMPLEX_RING;
      USE_THEN "wb" (fun th -> REWRITE_TAC[MATCH_MP th
        (CONJ (ASSUME `(k:complex->complex) IN B`)
              (ASSUME `(z:complex) IN upper_halfplane`))]) THEN
      REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_VEC_0]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`f:complex->complex`; `z:complex`] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [USE_THEN "cl"
     (MP_TAC o SPEC `x:((complex->complex)->complex->complex)->real`);
    USE_THEN "cl"
     (MP_TAC o SPEC `y:((complex->complex)->complex->complex)->real`)] THEN
  (ANTS_TAC THENL
    [MAP_EVERY X_GEN_TAC [`b:complex->complex`; `h:complex->complex`] THEN
     DISCH_TAC THEN
     USE_THEN "xy0"
      (MP_TAC o SPECL [`b:complex->complex`; `h:complex->complex`]) THEN
     ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
     ALL_TAC]) THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The Hecke algebra has a finite subset s0 of fdim S_2 operators that       *)
(* is a basis over C of the operators it spans on S_2.                       *)
(* ------------------------------------------------------------------------- *)

let GAMMA0_HECKE_ALGEBRA_EXISTS_REAL_BASIS = prove
 (`!N. ~(N = 0)
       ==> ?s0:((complex->complex)->complex->complex)->bool.
             FINITE s0 /\ s0 SUBSET ring_carrier(gamma0_hecke_algebra N {}) /\
             CARD s0 = fdim {f | cusp_form 2 (congruence_subgroup_0 N) f} /\
             (!c.
              (!f z. cusp_form 2 (congruence_subgroup_0 N) f /\
               z IN upper_halfplane
                         ==> vsum s0 (\t. c t * t f z) = Cx(&0))
                  ==> !t. t IN s0 ==> c t = Cx(&0)) /\
             (!t. t IN ring_carrier(gamma0_hecke_algebra N {})
                  ==> ?r:((complex->complex)->complex->complex)->real.
                        !f z. cusp_form 2 (congruence_subgroup_0 N) f /\
                            z IN upper_halfplane
                              ==> t f z = vsum s0 (\k. Cx(r k) * k f z))`,
  X_GEN_TAC `N:num` THEN DISCH_TAC THEN
  MP_TAC(SPEC `N:num` CUSP_FORM_FINRANK_SPAN_HECKE_ALGEBRA_EQ_FINRANK) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[GAMMA0_HECKE_ALGEBRAK_TWO] THEN
  DISCH_THEN(X_CHOOSE_THEN `s0:((complex->complex)->complex->complex)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "ind0")
       (LABEL_TAC "sp0")))))) THEN
  EXISTS_TAC `s0:((complex->complex)->complex->complex)->bool` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `N:num` GAMMA0_EXISTS_BASIS_HECKE_ALGEBRA_RATIONAL) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:(complex->complex)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "Bc")
     (CONJUNCTS_THEN2 (LABEL_TAC "ind") (CONJUNCTS_THEN2 (LABEL_TAC "span")
       (MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])))))) THEN
  DISCH_THEN(X_CHOOSE_THEN
    `m:((complex->complex)->complex->complex)->(complex->complex)->
       (complex->complex)->real` (LABEL_TAC "mm")) THEN
  SUBGOAL_THEN
   `!t:(complex->complex)->complex->complex.
      t IN s0 ==> t IN ring_carrier(gamma0_hecke_algebra N {})`
  (LABEL_TAC "sH") THENL
   [UNDISCH_TAC
     `(s0:((complex->complex)->complex->complex)->bool) SUBSET
      ring_carrier(gamma0_hecke_algebra N {})` THEN
    REWRITE_TAC[SUBSET] THEN MESON_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `t:(complex->complex)->complex->complex` THEN DISCH_TAC THEN
  USE_THEN "sp0" (MP_TAC o SPEC `t:(complex->complex)->complex->complex`) THEN
  ANTS_TAC THENL
   [MAP_EVERY EXISTS_TAC
     [`{t:(complex->complex)->complex->complex}`;
      `\u:(complex->complex)->complex->complex. Cx(&1)`] THEN
    REWRITE_TAC[FINITE_SING; SING_SUBSET; VSUM_SING] THEN BETA_TAC THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LID];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:((complex->complex)->complex->complex)->complex`
    (LABEL_TAC "tc")) THEN
  EXISTS_TAC `\k:(complex->complex)->complex->complex. Re(c k)` THEN
  BETA_TAC THEN
  SUBGOAL_THEN
   `!b h. b IN (B:(complex->complex)->bool) /\ h IN B
          ==> Cx(m (t:(complex->complex)->complex->complex) b h) =
              vsum (s0:((complex->complex)->complex->complex)->bool)
                (\k. c k * Cx(m k b h))`
  (LABEL_TAC "ab") THENL
   [MAP_EVERY X_GEN_TAC [`b:complex->complex`; `h:complex->complex`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `!z. z IN upper_halfplane
          ==> vsum B (\h':complex->complex.
                (Cx(m (t:(complex->complex)->complex->complex)
                      (b:complex->complex) h') -
                 vsum (s0:((complex->complex)->complex->complex)->bool)
                   (\k. c k * Cx(m k b h'))) * h' z) = Cx(&0)`
    MP_TAC THENL
     [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      SIMP_TAC[COMPLEX_SUB_RDISTRIB; VSUM_SUB;
               ASSUME `FINITE(B:(complex->complex)->bool)`] THEN
      REWRITE_TAC[COMPLEX_SUB_0] THEN
      TRANS_TAC EQ_TRANS `(t:(complex->complex)->complex->complex) b z` THEN
      CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN
        USE_THEN "mm" (MP_TAC o SPECL
          [`t:(complex->complex)->complex->complex`; `b:complex->complex`]) THEN
        ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      USE_THEN "Bc" (fun bc -> USE_THEN "tc" (fun th ->
        GEN_REWRITE_TAC LAND_CONV [MATCH_MP th
        (CONJ (MATCH_MP bc (ASSUME `(b:complex->complex) IN B`))
              (ASSUME `(z:complex) IN upper_halfplane`))])) THEN
      SIMP_TAC[GSYM VSUM_SWAP_CMUL_HECKEALGK;
        ASSUME `FINITE(s0:((complex->complex)->complex->complex)->bool)`;
        ASSUME `FINITE(B:(complex->complex)->bool)`] THEN
      MATCH_MP_TAC VSUM_EQ THEN
      X_GEN_TAC `k:(complex->complex)->complex->complex` THEN DISCH_TAC THEN
      BETA_TAC THEN AP_TERM_TAC THEN
      USE_THEN "mm" (MP_TAC o SPECL
        [`k:(complex->complex)->complex->complex`; `b:complex->complex`]) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [USE_THEN "sH" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          FIRST_ASSUM ACCEPT_TAC];
        ALL_TAC] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    DISCH_THEN(fun th -> USE_THEN "ind"
      (MP_TAC o SPEC `h:complex->complex` o BETA_RULE o C MATCH_MP th)) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[COMPLEX_SUB_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b h. b IN (B:(complex->complex)->bool) /\ h IN B
          ==> m (t:(complex->complex)->complex->complex) b h =
              sum (s0:((complex->complex)->complex->complex)->bool)
                (\k. Re(c k) * m k b h)`
  (LABEL_TAC "re") THENL
   [MAP_EVERY X_GEN_TAC [`b:complex->complex`; `h:complex->complex`] THEN
    STRIP_TAC THEN
    USE_THEN "ab" (MP_TAC o SPECL [`b:complex->complex`; `h:complex->complex`])
    THEN ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o AP_TERM `Re`) THEN
    SIMP_TAC[RE_CX; RE_VSUM; RE_MUL_CX;
      ASSUME `FINITE(s0:((complex->complex)->complex->complex)->bool)`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b z. b IN (B:(complex->complex)->bool) /\ z IN upper_halfplane
          ==> (t:(complex->complex)->complex->complex) b z =
              vsum (s0:((complex->complex)->complex->complex)->bool)
                (\k. Cx(Re(c k)) * k b z)`
  (LABEL_TAC "tb") THENL
   [MAP_EVERY X_GEN_TAC [`b:complex->complex`; `z:complex`] THEN
    STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `vsum (s0:((complex->complex)->complex->complex)->bool)
        (\k. Cx(Re(c k)) *
             vsum B (\h. Cx(m k (b:complex->complex) h) * h (z:complex)))` THEN
    CONJ_TAC THENL
     [SIMP_TAC[VSUM_SWAP_CMUL_HECKEALGK;
        ASSUME `FINITE(s0:((complex->complex)->complex->complex)->bool)`;
        ASSUME `FINITE(B:(complex->complex)->bool)`] THEN
      REWRITE_TAC[GSYM CX_MUL; VSUM_CX] THEN
      USE_THEN "mm" (MP_TAC o SPECL
        [`t:(complex->complex)->complex->complex`; `b:complex->complex`]) THEN
      ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP (CONJUNCT2 th)
        (ASSUME `(z:complex) IN upper_halfplane`)]) THEN
      MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `h:complex->complex` THEN
      DISCH_TAC THEN BETA_TAC THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
      USE_THEN "re" MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC VSUM_EQ THEN
      X_GEN_TAC `k:(complex->complex)->complex->complex` THEN DISCH_TAC THEN
      BETA_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
      USE_THEN "mm" (MP_TAC o SPECL
        [`k:(complex->complex)->complex->complex`; `b:complex->complex`]) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [USE_THEN "sH" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          FIRST_ASSUM ACCEPT_TAC];
        ALL_TAC] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`f:complex->complex`; `z:complex`] THEN STRIP_TAC THEN
  USE_THEN "span" (MP_TAC o SPEC `f:complex->complex`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:(complex->complex)->complex`
    (LABEL_TAC "fd")) THEN
  SUBGOAL_THEN
   `!u:(complex->complex)->complex->complex.
      u IN ring_carrier(gamma0_hecke_algebra N {})
      ==> u f z = vsum B (\h. d h * u h (z:complex))`
  (LABEL_TAC "lin") THENL
   [X_GEN_TAC `u:(complex->complex)->complex->complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC QH_HECKE_VSUM_UHP THEN EXISTS_TAC `N:num` THEN
    ASM_REWRITE_TAC[GAMMA0_HECKE_ALGEBRAK_TWO];
    ALL_TAC] THEN
  USE_THEN "lin" (fun th -> REWRITE_TAC[MATCH_MP th
    (ASSUME `(t:(complex->complex)->complex->complex) IN
             ring_carrier(gamma0_hecke_algebra N {})`)]) THEN
  TRANS_TAC EQ_TRANS
   `vsum (s0:((complex->complex)->complex->complex)->bool)
      (\k. Cx(Re(c k)) * vsum B (\h. d h * k h (z:complex)))` THEN
  CONJ_TAC THENL
   [TRANS_TAC EQ_TRANS
     `vsum B (\h. d h *
        vsum (s0:((complex->complex)->complex->complex)->bool)
          (\k. Cx(Re(c k)) * k h (z:complex)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `h:complex->complex` THEN
      DISCH_TAC THEN BETA_TAC THEN AP_TERM_TAC THEN
      USE_THEN "tb" MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      SIMP_TAC[GSYM VSUM_COMPLEX_LMUL;
        ASSUME `FINITE(s0:((complex->complex)->complex->complex)->bool)`;
        ASSUME `FINITE(B:(complex->complex)->bool)`] THEN
      MP_TAC(ISPECL
       [`\h:complex->complex. \k:(complex->complex)->complex->complex.
           d h * Cx(Re(c k)) * k h (z:complex)`;
        `B:(complex->complex)->bool`;
        `s0:((complex->complex)->complex->complex)->bool`] VSUM_SWAP) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      BETA_TAC THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC VSUM_EQ THEN
      X_GEN_TAC `k:(complex->complex)->complex->complex` THEN DISCH_TAC THEN
      BETA_TAC THEN MATCH_MP_TAC VSUM_EQ THEN
      X_GEN_TAC `h:complex->complex` THEN DISCH_TAC THEN BETA_TAC THEN
      CONV_TAC COMPLEX_RING];
    MATCH_MP_TAC VSUM_EQ THEN
    X_GEN_TAC `k:(complex->complex)->complex->complex` THEN DISCH_TAC THEN
    BETA_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
    USE_THEN "lin" MATCH_MP_TAC THEN
    USE_THEN "sH" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* An R-independent finite subset of the period lattice has at most          *)
(* 2 * fdim S_2 elements.                                                    *)
(* ------------------------------------------------------------------------- *)

let GAMMA0_PERIOD_REAL_INDEPENDENT_CARD_LE = prove
 (`!N (B:((complex->complex)->complex)->bool).
     ~(N = 0) /\ FINITE B /\ B SUBSET gamma0_period_lattice N /\
     (!c:((complex->complex)->complex)->real.
        (!f. cusp_form 2 (congruence_subgroup_0 N) f
             ==> vsum B (\b. Cx(c b) * b f) = Cx(&0))
        ==> !b. b IN B ==> c b = &0)
     ==> CARD B <= 2 * fdim {f | cusp_form 2 (congruence_subgroup_0 N) f}`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rind")))) THEN
  MP_TAC(SPEC `N:num` GAMMA0_EXISTS_BASIS_HECKE_RATIONAL) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `B0:(complex->complex)->bool` MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "B0c")
    (CONJUNCTS_THEN2 (LABEL_TAC "bind")
      (CONJUNCTS_THEN2 (LABEL_TAC "bspan") (K ALL_TAC))))) THEN
  SUBGOAL_THEN
   `fdim {f | cusp_form 2 (congruence_subgroup_0 N) f} =
       CARD(B0:(complex->complex)->bool)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC FDIM_BASIS THEN REWRITE_TAC[FSPACE_CUSP_GAMMA0] THEN
    REWRITE_TAC[fbasis; findep; SUBSET; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `2 * CARD(B0:(complex->complex)->bool) = CARD(B0 CROSS (:bool))`
  SUBST1_TAC THENL
   [SIMP_TAC[CARD_CROSS; FINITE_BOOL; CARD_BOOL;
             ASSUME `FINITE(B0:(complex->complex)->bool)`] THEN ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPEC `real_ring` FUNCTIONS_INDEPENDENT_CARD_LE) THEN
  EXISTS_TAC
   `\b:(complex->complex)->complex. \p:(complex->complex)#bool.
      if SND p then Re(b(FST p)) else Im(b(FST p))` THEN
  REWRITE_TAC[FIELD_REAL_RING; REAL_RING_CLAUSES; REAL_RING_SUM; IN_UNIV] THEN
  SIMP_TAC[FINITE_CROSS; FINITE_BOOL;
           ASSUME `FINITE(B0:(complex->complex)->bool)`;
           ASSUME `FINITE(B:((complex->complex)->complex)->bool)`] THEN
  X_GEN_TAC `r:((complex->complex)->complex)->real` THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_UNIV] THEN
  DISCH_THEN(LABEL_TAC "z" o REWRITE_RULE[FST; SND] o BETA_RULE) THEN
  USE_THEN "rind" MATCH_MP_TAC THEN
  SUBGOAL_THEN
   `!h. h IN B0
        ==> vsum B (\b:(complex->complex)->complex. Cx(r b) * b h) = Cx(&0)`
  (LABEL_TAC "h0") THENL
   [X_GEN_TAC `h:complex->complex` THEN DISCH_TAC THEN
    REWRITE_TAC[COMPLEX_EQ; RE_CX; IM_CX] THEN
    SIMP_TAC[RE_VSUM; IM_VSUM; RE_MUL_CX; IM_MUL_CX;
             ASSUME `FINITE(B:((complex->complex)->complex)->bool)`] THEN
    REMOVE_THEN "z" (fun th ->
      MP_TAC(SPECL [`h:complex->complex`; `T`] th) THEN
      MP_TAC(SPECL [`h:complex->complex`; `F`] th)) THEN
    REWRITE_TAC[ASSUME `(h:complex->complex) IN B0`] THEN SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN
  USE_THEN "bspan" (MP_TAC o SPEC `f:complex->complex`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:(complex->complex)->complex` ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!b:(complex->complex)->complex. b IN B
        ==> b f = vsum B0 (\h. d h * b h)`
  (LABEL_TAC "bf") THENL
   [X_GEN_TAC `b:(complex->complex)->complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`N:num`; `b:(complex->complex)->complex`]
      GAMMA0_PERIOD_LATTICE_LINEAR_UHP) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
      DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "badd")
      (CONJUNCTS_THEN2 (LABEL_TAC "bsc") (LABEL_TAC "buhp"))) THEN
    MP_TAC(ISPECL [`N:num`; `b:(complex->complex)->complex`;
                   `B0:(complex->complex)->bool`;
                   `d:(complex->complex)->complex`]
      CUSP_FORM_FUNCTIONAL_VSUM_COMB) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
         [USE_THEN "badd" MATCH_MP_TAC THEN CONJ_TAC THEN
          FIRST_ASSUM ACCEPT_TAC;
          USE_THEN "bsc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
        FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "B0c" ACCEPT_TAC];
      ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
    USE_THEN "buhp" MATCH_MP_TAC THEN BETA_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `vsum B (\b:(complex->complex)->complex.
      Cx(r b) * vsum B0 (\h. (d:(complex->complex)->complex) h * b h))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `b:(complex->complex)->complex` THEN
    DISCH_TAC THEN BETA_TAC THEN AP_TERM_TAC THEN
    USE_THEN "bf" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SIMP_TAC[GSYM VSUM_COMPLEX_LMUL;
           ASSUME `FINITE(B:((complex->complex)->complex)->bool)`;
           ASSUME `FINITE(B0:(complex->complex)->bool)`] THEN
  MP_TAC(ISPECL
   [`\b:(complex->complex)->complex. \h:complex->complex.
       Cx(r b) * (d:(complex->complex)->complex) h * b h`;
    `B:((complex->complex)->complex)->bool`;
    `B0:(complex->complex)->bool`] VSUM_SWAP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  BETA_TAC THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
  X_GEN_TAC `h:complex->complex` THEN DISCH_TAC THEN BETA_TAC THEN
  TRANS_TAC EQ_TRANS
   `(d:(complex->complex)->complex) h *
    vsum B (\b:(complex->complex)->complex. Cx(r b) * b h)` THEN
  CONJ_TAC THENL
   [SIMP_TAC[GSYM VSUM_COMPLEX_LMUL;
             ASSUME `FINITE(B:((complex->complex)->complex)->bool)`] THEN
    MATCH_MP_TAC VSUM_EQ THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
    CONV_TAC COMPLEX_RING;
    USE_THEN "h0" (fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `(h:complex->complex) IN B0`)]) THEN
    REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_VEC_0]]);;

(* ------------------------------------------------------------------------- *)
(* Independence of the real coordinates of the functionals                   *)
(* f -> a_1(t f) and f -> ii * a_1(t f) for t in s0.                         *)
(* ------------------------------------------------------------------------- *)

let GAMMA0_HECKE_QCOEFF_ONE_REAL_COORDS_INDEPENDENT = prove
 (`!N (B:((complex->complex)->complex)->bool)
     (s0:((complex->complex)->complex->complex)->bool)
     (u:((complex->complex)->complex->complex)#bool
        ->((complex->complex)->complex)->real).
     ~(N = 0) /\ FINITE B /\ FINITE s0 /\
     s0 SUBSET ring_carrier(gamma0_hecke_algebra N {}) /\
     (!c.
      (!f z. cusp_form 2 (congruence_subgroup_0 N) f /\ z IN upper_halfplane
                 ==> vsum s0 (\t. c t * t f z) = Cx(&0))
          ==> !t. t IN s0 ==> c t = Cx(&0)) /\
     (!k f. k IN s0 /\ cusp_form 2 (congruence_subgroup_0 N) f
            ==> qcoefficient (&1) (k f) 1 = vsum B (\b. Cx(u(k,T) b) * b f) /\
                ii * qcoefficient (&1) (k f) 1 =
                    vsum B (\b. Cx(u(k,F) b) * b f))
     ==> !c. (!b. b IN B
                  ==> sum (s0 CROSS (:bool)) (\j. c j * u j b) = &0)
             ==> !j. j IN s0 CROSS (:bool) ==> c j = &0`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "ind") (LABEL_TAC "co")))))) THEN
  X_GEN_TAC `c:((complex->complex)->complex->complex)#bool->real` THEN
  DISCH_THEN(LABEL_TAC "z0") THEN
  MP_TAC(BETA_RULE(ISPECL
   [`N:num`; `s0:((complex->complex)->complex->complex)->bool`;
    `\t:(complex->complex)->complex->complex.
       (c:((complex->complex)->complex->complex)#bool->real)(t,T)`;
    `\t:(complex->complex)->complex->complex.
       (c:((complex->complex)->complex->complex)#bool->real)(t,F)`]
    CUSP_FORM_HECKE_REAL_COMB_QCOEFF_ONE_EQ_ZERO)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS
     `vsum s0 (\t:(complex->complex)->complex->complex.
        Cx((c:((complex->complex)->complex->complex)#bool->real)(t,T)) *
        vsum B (\b:(complex->complex)->complex. Cx(u(t,T) b) * b f) +
        Cx(c(t,F)) *
        vsum B (\b:(complex->complex)->complex. Cx(u(t,F) b) * b f))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN
      X_GEN_TAC `t:(complex->complex)->complex->complex` THEN
      DISCH_TAC THEN BETA_TAC THEN
      USE_THEN "co" (MP_TAC o SPECL
        [`t:(complex->complex)->complex->complex`; `f:complex->complex`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]);
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `vsum B (\b:(complex->complex)->complex.
        Cx(sum (s0 CROSS (:bool))
          (\j. (c:((complex->complex)->complex->complex)#bool->real) j *
               u j b)) * b f)` THEN
    CONJ_TAC THENL
     [ALL_TAC;
      REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
      X_GEN_TAC `b:(complex->complex)->complex` THEN DISCH_TAC THEN
      BETA_TAC THEN
      USE_THEN "z0" (fun th -> REWRITE_TAC[MATCH_MP th
        (ASSUME `(b:(complex->complex)->complex) IN B`)]) THEN
      REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0]] THEN
    SIMP_TAC[SUM_CROSS_UNIV_BOOL; ASSUME
      `FINITE(s0:((complex->complex)->complex->complex)->bool)`] THEN
    REWRITE_TAC[GSYM VSUM_CX; CX_ADD; CX_MUL] THEN
    SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; GSYM VSUM_ADD; GSYM VSUM_COMPLEX_RMUL;
             ASSUME `FINITE(B:((complex->complex)->complex)->bool)`;
             ASSUME
               `FINITE(s0:((complex->complex)->complex->complex)->bool)`] THEN
    GEN_REWRITE_TAC RAND_CONV [MATCH_MP VSUM_SWAP (CONJ
      (ASSUME `FINITE(B:((complex->complex)->complex)->bool)`)
      (ASSUME `FINITE(s0:((complex->complex)->complex->complex)->bool)`))] THEN
    BETA_TAC THEN MATCH_MP_TAC VSUM_EQ THEN
    X_GEN_TAC `t:(complex->complex)->complex->complex` THEN DISCH_TAC THEN
    BETA_TAC THEN MATCH_MP_TAC VSUM_EQ THEN
    X_GEN_TAC `b:(complex->complex)->complex` THEN DISCH_TAC THEN
    BETA_TAC THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "k5") THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_UNIV] THEN
  MAP_EVERY X_GEN_TAC [`t:(complex->complex)->complex->complex`; `p:bool`] THEN
  DISCH_TAC THEN REWRITE_TAC[GSYM CX_INJ] THEN
  BOOL_CASES_TAC `p:bool` THENL
   [USE_THEN "ind" (MP_TAC o SPEC
     `\t:(complex->complex)->complex->complex.
        Cx((c:((complex->complex)->complex->complex)#bool->real)(t,T))`);
    USE_THEN "ind" (MP_TAC o SPEC
     `\t:(complex->complex)->complex->complex.
        Cx((c:((complex->complex)->complex->complex)#bool->real)(t,F))`)] THEN
  BETA_TAC THEN
  (ANTS_TAC THENL
    [MAP_EVERY X_GEN_TAC [`f:complex->complex`; `z:complex`] THEN
     DISCH_TAC THEN
     USE_THEN "k5" (MP_TAC o SPECL [`f:complex->complex`; `z:complex`]) THEN
     ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
     DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]));;

(* ------------------------------------------------------------------------- *)
(* An R-independent integral basis of the period lattice has exactly         *)
(* 2 * fdim S_2 elements.                                                    *)
(* ------------------------------------------------------------------------- *)

let GAMMA0_PERIOD_BASIS_CARD_EQ_TWICE_FDIM = prove
 (`!N (B:((complex->complex)->complex)->bool).
     ~(N = 0) /\ FINITE B /\ B SUBSET gamma0_period_lattice N /\
     (!x. x IN gamma0_period_lattice N
          ==> ?c:((complex->complex)->complex)->int.
                !f. cusp_form 2 (congruence_subgroup_0 N) f
                    ==> x f = vsum B (\b. Cx(real_of_int(c b)) * b f)) /\
     (!c:((complex->complex)->complex)->real.
        (!f. cusp_form 2 (congruence_subgroup_0 N) f
             ==> vsum B (\b. Cx(c b) * b f) = Cx(&0))
        ==> !b. b IN B ==> c b = &0) /\
     (!lam.
      (!f g a. cusp_form 2 (congruence_subgroup_0 N) f /\
       cusp_form 2 (congruence_subgroup_0 N) g
                     ==> lam(\z. f z + g z) = lam f + lam g /\
                         lam(\z. a * f z) = a * lam f) /\
            (!f g. cusp_form 2 (congruence_subgroup_0 N) f /\
             cusp_form 2 (congruence_subgroup_0 N) g /\
                   (!z. z IN upper_halfplane ==> f z = g z)
                   ==> lam f = lam g)
            ==> ?c:((complex->complex)->complex)->real.
                  !f. cusp_form 2 (congruence_subgroup_0 N) f
                      ==> lam f = vsum B (\b. Cx(c b) * b f))
     ==> CARD B = 2 * fdim {f | cusp_form 2 (congruence_subgroup_0 N) f}`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "span")))))) THEN
  REWRITE_TAC[GSYM LE_ANTISYM] THEN CONJ_TAC THENL
   [MATCH_MP_TAC GAMMA0_PERIOD_REAL_INDEPENDENT_CARD_LE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC `N:num` GAMMA0_HECKE_ALGEBRA_EXISTS_REAL_BASIS) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `s0:((complex->complex)->complex->complex)->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 (LABEL_TAC "ind") (K ALL_TAC)))))) THEN
  SUBGOAL_THEN
   `!f g a. cusp_form 2 (congruence_subgroup_0 N) f /\
       cusp_form 2 (congruence_subgroup_0 N) g
            ==> qcoefficient (&1) (\z. f z + g z) 1 =
                qcoefficient (&1) f 1 + qcoefficient (&1) g 1 /\
                qcoefficient (&1) (\z. a * f z) 1 = a * qcoefficient (&1) f 1`
  (LABEL_TAC "qlin") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`2`; `N:num`; `f:complex->complex`; `g:complex->complex`]
      QCOEFF_GAMMA0_ADD) THEN
    MP_TAC(ISPECL [`2`; `N:num`; `a:complex`; `f:complex->complex`]
      QCOEFF_GAMMA0_CMUL) THEN
    ASM_SIMP_TAC[CUSP_FORM_IMP_MODULAR_FORM];
    ALL_TAC] THEN
  USE_THEN "span" (MP_TAC o BETA_RULE o
    SPEC `\f:complex->complex. qcoefficient (&1) f 1`) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "qlin" ACCEPT_TAC;
      REPEAT STRIP_TAC THEN AP_THM_TAC THEN
      MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `c1:((complex->complex)->complex)->real`
      (LABEL_TAC "c1"))] THEN
  USE_THEN "span" (MP_TAC o BETA_RULE o
    SPEC `\f:complex->complex. ii * qcoefficient (&1) f 1`) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC
       [`f:complex->complex`; `g:complex->complex`; `a:complex`] THEN
      DISCH_TAC THEN USE_THEN "qlin" (MP_TAC o SPECL
        [`f:complex->complex`; `g:complex->complex`; `a:complex`]) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC) THEN
      CONV_TAC COMPLEX_RING;
      REPEAT STRIP_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN
      MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `c2:((complex->complex)->complex)->real`
      (LABEL_TAC "c2"))] THEN
  SUBGOAL_THEN
   `!k. k IN s0
        ==> ?m:((complex->complex)->complex)->((complex->complex)->complex)
               ->int.
              !lam c f.
                (!g. cusp_form 2 (congruence_subgroup_0 N) g
                     ==> lam g = vsum B (\b. Cx(c b) * b g)) /\
                cusp_form 2 (congruence_subgroup_0 N) f
                ==> lam (k f) =
                    vsum B (\b'. Cx(sum B (\b. c b * real_of_int(m b b'))) *
                                 b' f)`
  MP_TAC THENL
   [X_GEN_TAC `k:(complex->complex)->complex->complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`N:num`; `B:((complex->complex)->complex)->bool`;
                   `k:(complex->complex)->complex->complex`]
      GAMMA0_PERIOD_BASIS_HECKE_INTEGER_MATRIX) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
      FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(X_CHOOSE_THEN
        `m:((complex->complex)->complex)->((complex->complex)->complex)->int`
        (CONJUNCTS_THEN2 (K ALL_TAC) ASSUME_TAC)) THEN
      EXISTS_TAC
        `m:((complex->complex)->complex)->((complex->complex)->complex)->int`
      THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `M:((complex->complex)->complex->complex)->((complex->complex)->complex)
       ->((complex->complex)->complex)->int` (LABEL_TAC "M")) THEN
  SUBGOAL_THEN
   `?u:((complex->complex)->complex->complex)#bool
       ->((complex->complex)->complex)->real.
      !k f. k IN s0 /\ cusp_form 2 (congruence_subgroup_0 N) f
            ==> qcoefficient (&1) (k f) 1 = vsum B (\b. Cx(u(k,T) b) * b f) /\
                ii * qcoefficient (&1) (k f) 1 =
                    vsum B (\b. Cx(u(k,F) b) * b f)`
  (X_CHOOSE_THEN
    `u:((complex->complex)->complex->complex)#bool
       ->((complex->complex)->complex)->real` (LABEL_TAC "uco")) THENL
   [EXISTS_TAC
     `\j:((complex->complex)->complex->complex)#bool.
      \b':(complex->complex)->complex.
        if SND j
        then sum (B:((complex->complex)->complex)->bool)
               (\b. (c1:((complex->complex)->complex)->real) b *
                    real_of_int((M:((complex->complex)->complex->complex)
                      ->((complex->complex)->complex)
                      ->((complex->complex)->complex)->int) (FST j) b b'))
        else sum B
               (\b. (c2:((complex->complex)->complex)->real) b *
                    real_of_int(M (FST j) b b'))` THEN
    BETA_TAC THEN REWRITE_TAC[FST; SND] THEN
    MAP_EVERY X_GEN_TAC
     [`k:(complex->complex)->complex->complex`; `f:complex->complex`] THEN
    STRIP_TAC THEN
    USE_THEN "M" (fun mth -> USE_THEN "c1" (fun c1th -> USE_THEN "c2"
     (fun c2th ->
      let th = MATCH_MP mth
        (ASSUME `(k:(complex->complex)->complex->complex) IN s0`) in
      let cf = ASSUME `cusp_form 2 (congruence_subgroup_0 N) f` in
      CONJ_TAC THENL
       [ACCEPT_TAC(MP (BETA_RULE(SPECL
         [`\g:complex->complex. qcoefficient (&1) g 1`;
          `c1:((complex->complex)->complex)->real`;
          `f:complex->complex`] th)) (CONJ c1th cf));
        ACCEPT_TAC(MP (BETA_RULE(SPECL
         [`\g:complex->complex. ii * qcoefficient (&1) g 1`;
          `c2:((complex->complex)->complex)->real`;
          `f:complex->complex`] th)) (CONJ c2th cf))])));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `2 * fdim {f | cusp_form 2 (congruence_subgroup_0 N) f} =
    CARD((s0:((complex->complex)->complex->complex)->bool) CROSS (:bool))`
  SUBST1_TAC THENL
   [SIMP_TAC[CARD_CROSS; FINITE_BOOL; CARD_BOOL; ASSUME
      `FINITE(s0:((complex->complex)->complex->complex)->bool)`] THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPEC `real_ring` FUNCTIONS_INDEPENDENT_CARD_LE) THEN
  EXISTS_TAC
   `u:((complex->complex)->complex->complex)#bool
      ->((complex->complex)->complex)->real` THEN
  REWRITE_TAC[FIELD_REAL_RING; REAL_RING_CLAUSES; REAL_RING_SUM; IN_UNIV] THEN
  SIMP_TAC[FINITE_CROSS; FINITE_BOOL;
           ASSUME `FINITE(s0:((complex->complex)->complex->complex)->bool)`;
           ASSUME `FINITE(B:((complex->complex)->complex)->bool)`] THEN
  MATCH_MP_TAC GAMMA0_HECKE_QCOEFF_ONE_REAL_COORDS_INDEPENDENT THEN
  EXISTS_TAC `N:num` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Cramer's rule through the cofactor matrix in a commutative ring.          *)
(* ------------------------------------------------------------------------- *)

let RING_DET_ADJUGATE_SOLVE = prove
 (`!(r:B ring) s (a:A->A->B) e i.
        FINITE s /\ i IN s /\
        (!i j. i IN s /\ j IN s ==> a i j IN ring_carrier r) /\
        (!k. k IN s ==> e k IN ring_carrier r)
        ==> ring_sum r s
              (\j. ring_mul r (a i j)
                     (ring_sum r s
                        (\k. ring_mul r (ring_cofactor r s a k j) (e k)))) =
            ring_mul r (ring_det r s a) (e i)`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r s (\j:A. ring_sum r s (\k:A.
       ring_mul r (ring_mul r ((a:A->A->B) i j) (ring_cofactor r s a k j))
                  ((e:A->B) k)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:A` THEN DISCH_TAC THEN
    BETA_TAC THEN
    MP_TAC(ISPECL
     [`r:B ring`;
      `\k:A. ring_mul r (ring_cofactor r s (a:A->A->B) k j) ((e:A->B) k)`;
      `(a:A->A->B) i j`; `s:A->bool`] RING_SUM_LMUL) THEN
    ASM_SIMP_TAC[RING_MUL; RING_COFACTOR] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `k:A` THEN DISCH_TAC THEN
    BETA_TAC THEN MATCH_MP_TAC RING_MUL_ASSOC THEN
    ASM_SIMP_TAC[RING_COFACTOR];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:B ring`;
    `\j:A k:A. ring_mul r
       (ring_mul r ((a:A->A->B) i j) (ring_cofactor r s a k j)) ((e:A->B) k)`;
    `s:A->bool`; `s:A->bool`] RING_SUM_SWAP) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL; RING_COFACTOR]; ALL_TAC] THEN
  BETA_TAC THEN DISCH_THEN SUBST1_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r s (\k:A. if k = i
                        then ring_mul r (ring_det r s (a:A->A->B)) ((e:A->B) i)
                        else ring_0 r)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `k:A` THEN DISCH_TAC THEN
    BETA_TAC THEN
    MP_TAC(ISPECL
     [`r:B ring`;
      `\j:A. ring_mul r ((a:A->A->B) i j) (ring_cofactor r s a k j)`;
      `(e:A->B) k`; `s:A->bool`] RING_SUM_RMUL) THEN
    ASM_SIMP_TAC[RING_MUL; RING_COFACTOR] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`r:B ring`; `s:A->bool`; `a:A->A->B`; `i:A`; `k:A`]
      RING_DET_ADJUGATE_ROWS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_CASES_TAC `k:A = i` THENL
     [ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[RING_MUL_LZERO]];
    REWRITE_TAC[RING_SUM_DELTA] THEN ASM_SIMP_TAC[RING_MUL; RING_DET]]);;

(* ------------------------------------------------------------------------- *)
(* Linear algebra: an R-independent family of real points indexed by         *)
(* s0 x bool gives a matching of B with s0 x bool whose integer              *)
(* determinant is nonzero.                                                   *)
(* ------------------------------------------------------------------------- *)

let PAIR_FAMILY_INTEGER_POINT_DET_NONZERO = prove
 (`!(B:I->bool) (s0:K->bool) (M:K->I->I->int) (c1:I->real) (c2:I->real).
     FINITE B /\ FINITE s0 /\ CARD B = CARD(s0 CROSS (:bool)) /\
     (!x. (!i. i IN B
               ==> sum (s0 CROSS (:bool))
                     (\j. x j * sum B (\b. (if SND j then c1 b else c2 b) *
                                           real_of_int(M (FST j) b i))) =
                   &0)
          ==> !j. j IN s0 CROSS (:bool) ==> x j = &0)
     ==> ?(beta:I->K#bool) (n:I#bool->int).
           (!j. j IN B ==> beta j IN s0 CROSS (:bool)) /\
           (!q. q IN s0 CROSS (:bool) ==> ?j. j IN B /\ beta j = q) /\
           (!j j'. j IN B /\ j' IN B /\ beta j = beta j' ==> j = j') /\
           ~(ring_det integer_ring B
               (\i j. isum B (\b. n(b,SND(beta j)) * M (FST(beta j)) b i)) =
             &0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ind")))) THEN
  SUBGOAL_THEN `FINITE((s0:K->bool) CROSS (:bool))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_CROSS; FINITE_BOOL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`B:I->bool`; `(s0:K->bool) CROSS (:bool)`]
    CARD_EQ_BIJECTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `beta:I->K#bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `beta:I->K#bool` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!g:K#bool->real. sum ((s0:K->bool) CROSS (:bool)) g =
                     sum (B:I->bool) (\j. g((beta:I->K#bool) j))`
  (LABEL_TAC "reix") THENL
   [GEN_TAC THEN
    SUBGOAL_THEN `(s0:K->bool) CROSS (:bool) = IMAGE (beta:I->K#bool) B`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_IMAGE] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`beta:I->K#bool`; `g:K#bool->real`; `B:I->bool`]
      SUM_IMAGE) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j:I. j IN B ==> (@j'. j' IN B /\ (beta:I->K#bool) j' = beta j) = j`
  (LABEL_TAC "sel") THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SELECT_UNIQUE THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_det real_ring (B:I->bool)
       (\i j. sum B (\b. (if SND((beta:I->K#bool) j) then (c1:I->real) b
                          else c2 b) *
                         real_of_int((M:K->I->I->int) (FST(beta j)) b i))) =
      &0)`
  (LABEL_TAC "dz") THENL
   [MP_TAC(ISPECL [`real_ring`; `B:I->bool`;
      `\i j. sum (B:I->bool)
               (\b. (if SND((beta:I->K#bool) j) then (c1:I->real) b
                     else c2 b) *
                    real_of_int((M:K->I->I->int) (FST(beta j)) b i))`]
      RING_DET_INDEPENDENT_COLUMNS) THEN
    REWRITE_TAC[FIELD_REAL_RING; REAL_RING_CLAUSES; REAL_RING_SUM; IN_UNIV] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN BETA_TAC THEN
    X_GEN_TAC `c:I->real` THEN DISCH_TAC THEN
    USE_THEN "ind" (MP_TAC o SPEC
      `\q:K#bool. (c:I->real)(@j. j IN B /\ (beta:I->K#bool) j = q)`) THEN
    BETA_TAC THEN ANTS_TAC THENL
     [X_GEN_TAC `i:I` THEN DISCH_TAC THEN
      USE_THEN "reix" (fun th -> REWRITE_TAC[th]) THEN BETA_TAC THEN
      TRANS_TAC EQ_TRANS
       `sum (B:I->bool)
          (\j. sum B (\b. (if SND((beta:I->K#bool) j) then (c1:I->real) b
                           else c2 b) *
                          real_of_int((M:K->I->I->int) (FST(beta j)) b i)) *
               (c:I->real) j)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `j:I` THEN DISCH_TAC THEN
        BETA_TAC THEN
        USE_THEN "sel" (fun th -> REWRITE_TAC[MATCH_MP th
          (ASSUME `(j:I) IN B`)]) THEN
        MATCH_ACCEPT_TAC REAL_MUL_SYM;
        ASM_SIMP_TAC[]];
      DISCH_THEN(LABEL_TAC "x0") THEN X_GEN_TAC `j:I` THEN DISCH_TAC THEN
      USE_THEN "sel" (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
        [SYM(MATCH_MP th (ASSUME `(j:I) IN B`))]) THEN
      USE_THEN "x0" MATCH_MP_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j:I. sum ((B:I->bool) CROSS (:bool))
              (\q. real_of_int
                     (if SND q = SND((beta:I->K#bool) j)
                      then (M:K->I->I->int) (FST(beta j)) (FST q) i
                      else &0) *
                   (if SND q then (c1:I->real)(FST q) else c2(FST q))) =
            sum B (\b. (if SND(beta j) then c1 b else c2 b) *
                       real_of_int(M (FST(beta j)) b i))`
  (LABEL_TAC "mz") THENL
   [REPEAT GEN_TAC THEN ASM_SIMP_TAC[SUM_CROSS_UNIV_BOOL] THEN
    MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `b:I` THEN DISCH_TAC THEN
    BETA_TAC THEN REWRITE_TAC[FST; SND] THEN
    BOOL_CASES_TAC `SND((beta:I->K#bool) j)` THEN
    REWRITE_TAC[int_of_num_th] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`real_ring`; `B:I->bool`; `(B:I->bool) CROSS (:bool)`;
    `\i j (q:I#bool). if SND q = SND((beta:I->K#bool) j)
                      then (M:K->I->I->int) (FST(beta j)) (FST q) i
                      else &0`;
    `\q:I#bool. if SND q then (c1:I->real)(FST q) else c2(FST q)`]
   RING_DET_LINEAR_NONZERO_AT_INTEGERS) THEN
  REWRITE_TAC[FIELD_REAL_RING; REAL_RING_CHAR; REAL_RING_CLAUSES;
              REAL_RING_SUM; REAL_RING_OF_INT; IN_UNIV] THEN
  BETA_TAC THEN USE_THEN "mz" (fun th -> REWRITE_TAC[th]) THEN
  ASM_SIMP_TAC[FINITE_CROSS; FINITE_BOOL] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:I#bool->int` MP_TAC) THEN
  SUBGOAL_THEN
   `!i j:I. sum ((B:I->bool) CROSS (:bool))
              (\q. real_of_int
                     (if SND q = SND((beta:I->K#bool) j)
                      then (M:K->I->I->int) (FST(beta j)) (FST q) i
                      else &0) *
                   real_of_int((n:I#bool->int) q)) =
            real_of_int(isum B (\b. n(b,SND(beta j)) * M (FST(beta j)) b i))`
  (fun th -> REWRITE_TAC[th]) THENL
   [REPEAT GEN_TAC THEN ASM_SIMP_TAC[SUM_CROSS_UNIV_BOOL; int_isum] THEN
    MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `b:I` THEN DISCH_TAC THEN
    BETA_TAC THEN REWRITE_TAC[FST; SND; int_mul_th] THEN
    BOOL_CASES_TAC `SND((beta:I->K#bool) j)` THEN
    REWRITE_TAC[int_of_num_th] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_DET_REAL_OF_INT] THEN DISCH_TAC THEN
  EXISTS_TAC `n:I#bool->int` THEN ONCE_REWRITE_TAC[int_eq] THEN
  ASM_REWRITE_TAC[int_of_num_th]);;

(* ------------------------------------------------------------------------- *)
(* The period lattice is closed under finite integer combinations.           *)
(* ------------------------------------------------------------------------- *)

let GAMMA0_PERIOD_LATTICE_INT_VSUM = prove
 (`!N (K:A->bool) (x:A->(complex->complex)->complex) (n:A->int).
     FINITE K /\ (!k. k IN K ==> x k IN gamma0_period_lattice N)
     ==> (\f. vsum K (\k. Cx(real_of_int(n k)) * x k f))
         IN gamma0_period_lattice N`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ] THEN
  SPEC_TAC(`K:A->bool`,`K:A->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[VSUM_CLAUSES; COMPLEX_VEC_0; GAMMA0_PERIOD_LATTICE_0] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `K:A->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`N:num`;
    `\f. Cx(real_of_int((n:A->int) a)) *
         (x:A->(complex->complex)->complex) a f`;
    `\f. vsum K (\k. Cx(real_of_int((n:A->int) k)) *
                     (x:A->(complex->complex)->complex) k f)`]
    GAMMA0_PERIOD_LATTICE_ADD) THEN
  BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC GAMMA0_PERIOD_LATTICE_INT_MUL THEN REWRITE_TAC[ETA_AX] THEN
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Elements of the period lattice commute with finite linear                 *)
(* combinations of cusp forms.                                               *)
(* ------------------------------------------------------------------------- *)

let GAMMA0_PERIOD_LATTICE_VSUM_COMB = prove
 (`!N (x:(complex->complex)->complex) (J:A->bool) (u:A->complex->complex) c.
     x IN gamma0_period_lattice N /\ FINITE J /\
     (!j. j IN J ==> cusp_form 2 (congruence_subgroup_0 N) (u j))
     ==> x (\z. vsum J (\j. c j * u j z)) = vsum J (\j. c j * x (u j))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`N:num`; `x:(complex->complex)->complex`]
    GAMMA0_PERIOD_LATTICE_LINEAR_UHP) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "add")
    (CONJUNCTS_THEN2 (LABEL_TAC "sc") (K ALL_TAC))) THEN
  MATCH_MP_TAC FSPACE_FUNCTIONAL_VSUM THEN
  EXISTS_TAC `{f:complex->complex | cusp_form 2 (congruence_subgroup_0 N) f}`
  THEN
  ASM_REWRITE_TAC[FSPACE_CUSP_GAMMA0; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN
  USE_THEN "add" (MP_TAC o SPECL
    [`\z:complex. a * (f:complex->complex) z`;
     `\z:complex. b * (g:complex->complex) z`]) THEN
  ASM_SIMP_TAC[CUSP_FORM_CMUL]);;

(* ------------------------------------------------------------------------- *)
(* A finite integer combination of Hecke operators acts pointwise as         *)
(* the integer combination of the operators.                                 *)
(* ------------------------------------------------------------------------- *)

let GAMMA0_HECKE_ALGEBRA_INT_COMB_APPLY = prove
 (`!N (J:A->bool) (h:A->(complex->complex)->complex->complex) (y:A->int)
    f z.
     FINITE J /\
     (!j. j IN J ==> h j IN ring_carrier(gamma0_hecke_algebra N {})) /\
     cusp_form 2 (congruence_subgroup_0 N) f /\ z IN upper_halfplane
     ==> ring_sum (gamma0_hecke_algebra N {}) J
           (\j. ring_mul (gamma0_hecke_algebra N {})
                  (ring_of_int (gamma0_hecke_algebra N {}) (y j)) (h j)) f z =
         vsum J (\j. Cx(real_of_int(y j)) * h j f z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM GAMMA0_HECKE_ALGEBRAK_TWO] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `?U:A->(complex->complex)->complex->complex.
      !j. j IN J ==> gamma0_hecke_algebra_opsk N 2 {} (U j) /\
                     (h:A->(complex->complex)->complex->complex) j =
                     heckerestk N 2 (U j)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `j:A` THEN
    REWRITE_TAC[GSYM RIGHT_IMP_EXISTS_THM] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`N:num`; `2`; `{}:num->bool`;
                   `(h:A->(complex->complex)->complex->complex) j`]
      IN_GAMMA0_HECKE_ALGEBRAK) THEN
    ANTS_TAC THENL [ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
    FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `heckerestk N 2
      (\f z. vsum J (\j. Cx(real_of_int((y:A->int) j)) *
                         (U:A->(complex->complex)->complex->complex) j f z))
      f z` THEN
  CONJ_TAC THENL
   [AP_THM_TAC THEN AP_THM_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_sum (gamma0_hecke_algebrak N 2 {}) J
        (\j. ring_mul (gamma0_hecke_algebrak N 2 {})
               (ring_of_int (gamma0_hecke_algebrak N 2 {}) ((y:A->int) j))
               (heckerestk N 2
                 ((U:A->(complex->complex)->complex->complex) j)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:A` THEN DISCH_TAC THEN
      BETA_TAC THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC GAMMA0_HECKE_ALGEBRAK_SUM_INT THEN
      ASM_SIMP_TAC[ARITH]];
    ASM_SIMP_TAC[HECKERESTK_UHP] THEN MATCH_MP_TAC VSUM_EQ THEN
    X_GEN_TAC `j:A` THEN DISCH_TAC THEN BETA_TAC THEN AP_TERM_TAC THEN
    ASM_SIMP_TAC[HECKERESTK_UHP]]);;

(* ------------------------------------------------------------------------- *)
(* Spanning: d times every lattice element is s v + t w.                     *)
(* ------------------------------------------------------------------------- *)

let GAMMA0_PERIOD_LATTICE_HECKE_PAIR_SPAN = prove
 (`!N (B:((complex->complex)->complex)->bool)
     (s0:((complex->complex)->complex->complex)->bool)
     (M:((complex->complex)->complex->complex)->((complex->complex)->complex)
        ->((complex->complex)->complex)->int)
     (beta:((complex->complex)->complex)
           ->((complex->complex)->complex->complex)#bool)
     (n:((complex->complex)->complex)#bool->int).
     ~(N = 0) /\ FINITE B /\ B SUBSET gamma0_period_lattice N /\
     (!x. x IN gamma0_period_lattice N
          ==> ?c:((complex->complex)->complex)->int.
                !f. cusp_form 2 (congruence_subgroup_0 N) f
                    ==> x f = vsum B (\b. Cx(real_of_int(c b)) * b f)) /\
     s0 SUBSET ring_carrier(gamma0_hecke_algebra N {}) /\
     (!k lam c f.
        k IN s0 /\
        (!g. cusp_form 2 (congruence_subgroup_0 N) g
             ==> lam g = vsum B (\b. Cx(c b) * b g)) /\
        cusp_form 2 (congruence_subgroup_0 N) f
        ==> lam (k f) =
            vsum B (\b'. Cx(sum B (\b. c b * real_of_int(M k b b'))) * b' f))
                /\
     (!j. j IN B ==> beta j IN s0 CROSS (:bool))
     ==> !x. x IN gamma0_period_lattice N
             ==> ?s t. s IN ring_carrier(gamma0_hecke_algebra N {}) /\
                       t IN ring_carrier(gamma0_hecke_algebra N {}) /\
                       !f. cusp_form 2 (congruence_subgroup_0 N) f
                           ==> Cx(real_of_int(abs(ring_det integer_ring B
                                 (\i j. isum B (\b. n(b,SND(beta j)) *
                                                    M (FST(beta j)) b i))))) *
                               x f =
                               vsum B (\b. Cx(real_of_int(n(b,T))) * b (s f)) +
                               vsum B (\b. Cx(real_of_int(n(b,F))) * b (t f))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "icoord")
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "M")
      (LABEL_TAC "beta"))))))) THEN
  X_GEN_TAC `x:(complex->complex)->complex` THEN DISCH_TAC THEN
  USE_THEN "icoord" (MP_TAC o SPEC `x:(complex->complex)->complex`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:((complex->complex)->complex)->int`
    (LABEL_TAC "e")) THEN
  ABBREV_TAC
   `A = \i j:(complex->complex)->complex.
          isum (B:((complex->complex)->complex)->bool)
           (\b. (n:((complex->complex)->complex)#bool->int)
                  (b,SND((beta:((complex->complex)->complex)
                         ->((complex->complex)->complex->complex)#bool) j)) *
                (M:((complex->complex)->complex->complex)
                   ->((complex->complex)->complex)
                   ->((complex->complex)->complex)->int)
                  (FST(beta j)) b i)` THEN
  ABBREV_TAC
   `D = ring_det integer_ring (B:((complex->complex)->complex)->bool)
          (A:((complex->complex)->complex)->((complex->complex)->complex)
             ->int)` THEN
  ABBREV_TAC `sg:int = if &0 <= (D:int) then &1 else --(&1)` THEN
  ABBREV_TAC
   `Y = \j:(complex->complex)->complex.
          isum (B:((complex->complex)->complex)->bool)
           (\k. ring_cofactor integer_ring B
                  (A:((complex->complex)->complex)
                     ->((complex->complex)->complex)
                     ->int) k j *
                (sg * (e:((complex->complex)->complex)->int) k))` THEN
  SUBGOAL_THEN
   `!i. i IN (B:((complex->complex)->complex)->bool)
        ==> isum B (\j. (A:((complex->complex)->complex)
                           ->((complex->complex)->complex)->int) i j *
                        (Y:((complex->complex)->complex)->int) j) =
            abs D * (e:((complex->complex)->complex)->int) i`
  (LABEL_TAC "solve") THENL
   [X_GEN_TAC `i:(complex->complex)->complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`integer_ring`; `B:((complex->complex)->complex)->bool`;
      `A:((complex->complex)->complex)->((complex->complex)->complex)->int`;
      `\k:(complex->complex)->complex.
         (sg:int) * (e:((complex->complex)->complex)->int) k`;
      `i:(complex->complex)->complex`] RING_DET_ADJUGATE_SOLVE) THEN
    ASM_REWRITE_TAC[INTEGER_RING; INTEGER_RING_SUM; IN_UNIV] THEN
    EXPAND_TAC "Y" THEN BETA_TAC THEN DISCH_THEN SUBST1_TAC THEN
    EXPAND_TAC "sg" THEN REWRITE_TAC[INT_ABS] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC INT_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j IN (B:((complex->complex)->complex)->bool)
        ==> FST((beta:((complex->complex)->complex)
                      ->((complex->complex)->complex->complex)#bool) j) IN
            (s0:((complex->complex)->complex->complex)->bool)`
  (LABEL_TAC "hs0") THENL
   [X_GEN_TAC `j:(complex->complex)->complex` THEN DISCH_TAC THEN
    USE_THEN "beta" (fun th -> MP_TAC(MATCH_MP th
      (ASSUME `(j:(complex->complex)->complex) IN B`))) THEN
    GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [GSYM PAIR] THEN
    SIMP_TAC[IN_CROSS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j IN (B:((complex->complex)->complex)->bool)
        ==> FST((beta:((complex->complex)->complex)
                      ->((complex->complex)->complex->complex)#bool) j) IN
            ring_carrier(gamma0_hecke_algebra N {})`
  (LABEL_TAC "hin") THENL
   [X_GEN_TAC `j:(complex->complex)->complex` THEN DISCH_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    USE_THEN "hs0" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  EXISTS_TAC
   `ring_sum (gamma0_hecke_algebra N {}) (B:((complex->complex)->complex)->bool)
     (\j. ring_mul (gamma0_hecke_algebra N {})
            (ring_of_int (gamma0_hecke_algebra N {})
               (if SND((beta:((complex->complex)->complex)
                             ->((complex->complex)->complex->complex)#bool) j)
                then (Y:((complex->complex)->complex)->int) j else &0))
            (FST(beta j)))` THEN
  EXISTS_TAC
   `ring_sum (gamma0_hecke_algebra N {}) (B:((complex->complex)->complex)->bool)
     (\j. ring_mul (gamma0_hecke_algebra N {})
            (ring_of_int (gamma0_hecke_algebra N {})
               (if SND((beta:((complex->complex)->complex)
                             ->((complex->complex)->complex->complex)#bool) j)
                then &0 else (Y:((complex->complex)->complex)->int) j))
            (FST(beta j)))` THEN
  REWRITE_TAC[RING_SUM] THEN
  X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!p (c:((complex->complex)->complex)->int).
      vsum (B:((complex->complex)->complex)->bool)
        (\b. Cx(real_of_int((n:((complex->complex)->complex)#bool->int)(b,p))) *
             b (ring_sum (gamma0_hecke_algebra N {}) B
                  (\j. ring_mul (gamma0_hecke_algebra N {})
                         (ring_of_int (gamma0_hecke_algebra N {}) (c j))
                         (FST((beta:((complex->complex)->complex)
                             ->((complex->complex)->complex->complex)#bool) j)))
                  f)) =
      vsum B (\j. Cx(real_of_int(c j)) *
                  vsum B (\b'. Cx(sum B (\b. real_of_int(n(b,p)) *
                                     real_of_int((M:((complex->complex)
                                       ->complex->complex)
                                       ->((complex->complex)->complex)
                                       ->((complex->complex)->complex)->int)
                                       (FST(beta j)) b b'))) * b' f))`
  (LABEL_TAC "Vsf") THENL
   [MAP_EVERY X_GEN_TAC
     [`p:bool`; `c:((complex->complex)->complex)->int`] THEN
    SUBGOAL_THEN
     `(\g:complex->complex.
         vsum (B:((complex->complex)->complex)->bool)
          (\b. Cx(real_of_int((n:((complex->complex)->complex)#bool->int)
                                (b,p))) * b g))
      IN gamma0_period_lattice N`
    (LABEL_TAC "VL") THENL
     [MP_TAC(ISPECL [`N:num`; `B:((complex->complex)->complex)->bool`;
        `\b:(complex->complex)->complex. b`;
        `\b:(complex->complex)->complex.
           (n:((complex->complex)->complex)#bool->int)(b,p)`]
        GAMMA0_PERIOD_LATTICE_INT_VSUM) THEN
      BETA_TAC THEN REWRITE_TAC[GSYM SUBSET] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "VL" (fun vl ->
      MP_TAC(SPECL
       [`ring_sum (gamma0_hecke_algebra N {})
           (B:((complex->complex)->complex)->bool)
           (\j. ring_mul (gamma0_hecke_algebra N {})
                  (ring_of_int (gamma0_hecke_algebra N {})
                     ((c:((complex->complex)->complex)->int) j))
                  (FST((beta:((complex->complex)->complex)
                         ->((complex->complex)->complex->complex)#bool) j)))
           (f:complex->complex)`;
        `\z. vsum (B:((complex->complex)->complex)->bool)
               (\j. Cx(real_of_int((c:((complex->complex)->complex)->int) j)) *
                    FST((beta:((complex->complex)->complex)
                         ->((complex->complex)->complex->complex)#bool) j)
                      (f:complex->complex) z)`]
       (CONJUNCT2(CONJUNCT2(BETA_RULE(MATCH_MP
          GAMMA0_PERIOD_LATTICE_LINEAR_UHP vl)))))) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [REWRITE_TAC[GSYM GAMMA0_HECKE_ALGEBRAK_TWO] THEN
        MATCH_MP_TAC(ISPECL [`N:num`; `2`; `{}:num->bool`]
          GAMMA0_HECKE_ALGEBRAK_CUSP) THEN
        REWRITE_TAC[RING_SUM; ARITH];
        MATCH_MP_TAC CUSP_FORM_VSUM THEN ASM_REWRITE_TAC[] THEN
        X_GEN_TAC `j:(complex->complex)->complex` THEN DISCH_TAC THEN
        BETA_TAC THEN REWRITE_TAC[ETA_AX] THEN
        REWRITE_TAC[GSYM GAMMA0_HECKE_ALGEBRAK_TWO] THEN
        MATCH_MP_TAC(ISPECL [`N:num`; `2`; `{}:num->bool`]
          GAMMA0_HECKE_ALGEBRAK_CUSP) THEN
        REWRITE_TAC[GAMMA0_HECKE_ALGEBRAK_TWO; ARITH] THEN
        USE_THEN "hin" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        X_GEN_TAC `z:complex` THEN DISCH_TAC THEN BETA_TAC THEN
        MATCH_MP_TAC GAMMA0_HECKE_ALGEBRA_INT_COMB_APPLY THEN
        ASM_REWRITE_TAC[] THEN USE_THEN "hin" ACCEPT_TAC];
      DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "VL" (fun vl ->
      MP_TAC(BETA_RULE(ISPECL
       [`N:num`;
        `\g:complex->complex.
           vsum (B:((complex->complex)->complex)->bool)
            (\b. Cx(real_of_int((n:((complex->complex)->complex)#bool->int)
                                  (b,p))) * b g)`;
        `B:((complex->complex)->complex)->bool`;
        `\j. FST((beta:((complex->complex)->complex)
                       ->((complex->complex)->complex->complex)#bool) j)
               (f:complex->complex)`;
        `\j. Cx(real_of_int((c:((complex->complex)->complex)->int) j))`]
       GAMMA0_PERIOD_LATTICE_VSUM_COMB))) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `j:(complex->complex)->complex` THEN DISCH_TAC THEN
      REWRITE_TAC[GSYM GAMMA0_HECKE_ALGEBRAK_TWO] THEN
      MATCH_MP_TAC(ISPECL [`N:num`; `2`; `{}:num->bool`]
        GAMMA0_HECKE_ALGEBRAK_CUSP) THEN
      REWRITE_TAC[GAMMA0_HECKE_ALGEBRAK_TWO; ARITH] THEN
      USE_THEN "hin" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC VSUM_EQ THEN
    X_GEN_TAC `j:(complex->complex)->complex` THEN DISCH_TAC THEN
    BETA_TAC THEN AP_TERM_TAC THEN
    USE_THEN "M" (MP_TAC o BETA_RULE o SPECL
     [`FST((beta:((complex->complex)->complex)
            ->((complex->complex)->complex->complex)#bool) j)`;
      `\g:complex->complex.
         vsum (B:((complex->complex)->complex)->bool)
          (\b. Cx(real_of_int((n:((complex->complex)->complex)#bool->int)
                                (b,p))) * b g)`;
      `\b:(complex->complex)->complex.
         real_of_int((n:((complex->complex)->complex)#bool->int)(b,p))`;
      `f:complex->complex`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "hs0" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  USE_THEN "Vsf" (fun th -> REWRITE_TAC[th]) THEN
  TRANS_TAC EQ_TRANS
   `vsum (B:((complex->complex)->complex)->bool)
      (\j. Cx(real_of_int((Y:((complex->complex)->complex)->int) j)) *
           vsum B (\b'. Cx(real_of_int
              ((A:((complex->complex)->complex)->((complex->complex)->complex)
                 ->int) b' j)) * b' (f:complex->complex)))` THEN
  CONJ_TAC THENL
   [USE_THEN "e" (fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `cusp_form 2 (congruence_subgroup_0 N) f`)]) THEN
    SIMP_TAC[GSYM VSUM_COMPLEX_LMUL;
             ASSUME `FINITE(B:((complex->complex)->complex)->bool)`] THEN
    GEN_REWRITE_TAC RAND_CONV [MATCH_MP VSUM_SWAP (CONJ
      (ASSUME `FINITE(B:((complex->complex)->complex)->bool)`)
      (ASSUME `FINITE(B:((complex->complex)->complex)->bool)`))] THEN
    BETA_TAC THEN MATCH_MP_TAC VSUM_EQ THEN
    X_GEN_TAC `b':(complex->complex)->complex` THEN DISCH_TAC THEN
    BETA_TAC THEN
    TRANS_TAC EQ_TRANS
     `Cx(sum (B:((complex->complex)->complex)->bool)
          (\j. real_of_int((A:((complex->complex)->complex)
                              ->((complex->complex)->complex)->int) b' j) *
               real_of_int((Y:((complex->complex)->complex)->int) j))) *
      b' (f:complex->complex)` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[GSYM int_mul_th; GSYM int_isum] THEN
      USE_THEN "solve" (fun th -> REWRITE_TAC[MATCH_MP th
        (ASSUME `(b':(complex->complex)->complex) IN B`)]) THEN
      REWRITE_TAC[int_mul_th; CX_MUL; COMPLEX_MUL_ASSOC];
      SIMP_TAC[GSYM VSUM_CX; GSYM VSUM_COMPLEX_RMUL;
               ASSUME `FINITE(B:((complex->complex)->complex)->bool)`] THEN
      MATCH_MP_TAC VSUM_EQ THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
      REWRITE_TAC[CX_MUL] THEN CONV_TAC COMPLEX_RING];
    SIMP_TAC[GSYM VSUM_ADD;
             ASSUME `FINITE(B:((complex->complex)->complex)->bool)`] THEN
    MATCH_MP_TAC VSUM_EQ THEN
    X_GEN_TAC `j:(complex->complex)->complex` THEN DISCH_TAC THEN
    BETA_TAC THEN
    ASM_CASES_TAC
     `SND((beta:((complex->complex)->complex)
              ->((complex->complex)->complex->complex)#bool) j)` THEN
    ASM_REWRITE_TAC[int_of_num_th; COMPLEX_MUL_LZERO; COMPLEX_ADD_RID;
                    COMPLEX_ADD_LID] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC VSUM_EQ THEN
    X_GEN_TAC `b':(complex->complex)->complex` THEN DISCH_TAC THEN
    BETA_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    EXPAND_TAC "A" THEN BETA_TAC THEN
    ASM_REWRITE_TAC[int_isum; int_mul_th]]);;

(* ------------------------------------------------------------------------- *)
(* Linear algebra: injectivity from a nonzero integer determinant.           *)
(* ------------------------------------------------------------------------- *)

let PAIR_FAMILY_INTEGER_DET_INJECTIVE = prove
 (`!(B:I->bool) (s0:K->bool) (M:K->I->I->int) (beta:I->K#bool)
    (n:I#bool->int) (R:K#bool->real).
     FINITE B /\
     (!j. j IN B ==> beta j IN s0 CROSS (:bool)) /\
     (!q. q IN s0 CROSS (:bool) ==> ?j. j IN B /\ beta j = q) /\
     (!j j'. j IN B /\ j' IN B /\ beta j = beta j' ==> j = j') /\
     ~(ring_det integer_ring B
         (\i j. isum B (\b. n(b,SND(beta j)) * M (FST(beta j)) b i)) = &0) /\
     (!i. i IN B
          ==> sum (s0 CROSS (:bool))
                (\q. R q * sum B (\b. real_of_int(n(b,SND q)) *
                                      real_of_int(M (FST q) b i))) = &0)
     ==> !q. q IN s0 CROSS (:bool) ==> R q = &0`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "det") (LABEL_TAC "z0")))))) THEN
  SUBGOAL_THEN
   `!g:K#bool->real. sum ((s0:K->bool) CROSS (:bool)) g =
                     sum (B:I->bool) (\j. g((beta:I->K#bool) j))`
  (LABEL_TAC "reix") THENL
   [GEN_TAC THEN
    SUBGOAL_THEN `(s0:K->bool) CROSS (:bool) = IMAGE (beta:I->K#bool) B`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_IMAGE] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`beta:I->K#bool`; `g:K#bool->real`; `B:I->bool`]
      SUM_IMAGE) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j:I. j IN B ==> (R:K#bool->real)((beta:I->K#bool) j) = &0`
  (LABEL_TAC "rb") THENL
   [GEN_REWRITE_TAC I [TAUT `p <=> ~ ~p`] THEN
    GEN_REWRITE_TAC RAND_CONV [NOT_FORALL_THM] THEN
    REWRITE_TAC[NOT_IMP] THEN DISCH_TAC THEN
    USE_THEN "det" MP_TAC THEN REWRITE_TAC[] THEN
    ONCE_REWRITE_TAC[int_eq] THEN REWRITE_TAC[int_of_num_th] THEN
    ASM_SIMP_TAC[GSYM RING_DET_REAL_OF_INT] THEN
    MP_TAC(ISPECL
     [`real_ring`; `B:I->bool`;
      `\i j:I. real_of_int(isum (B:I->bool)
         (\b. (n:I#bool->int)(b,SND((beta:I->K#bool) j)) *
              (M:K->I->I->int) (FST(beta j)) b i))`;
      `\j:I. (R:K#bool->real)((beta:I->K#bool) j)`]
      RING_DET_DEPENDENT_COLUMNS) THEN
    REWRITE_TAC[INTEGRAL_DOMAIN_REAL_RING; REAL_RING_CLAUSES; REAL_RING_SUM;
                IN_UNIV] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `i:I` THEN DISCH_TAC THEN
    USE_THEN "z0" (MP_TAC o SPEC `i:I`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "reix" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC SUM_EQ THEN
    X_GEN_TAC `j:I` THEN DISCH_TAC THEN BETA_TAC THEN
    REWRITE_TAC[int_isum; int_mul_th] THEN MATCH_ACCEPT_TAC REAL_MUL_SYM;
    ALL_TAC] THEN
  X_GEN_TAC `q:K#bool` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `q:K#bool` o check (is_forall o concl)) THEN
  ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Injectivity: s v + t w = 0 forces s and t to act as zero on the           *)
(* period lattice.                                                           *)
(* ------------------------------------------------------------------------- *)

let GAMMA0_PERIOD_LATTICE_HECKE_PAIR_INJECTIVE = prove
 (`!N (B:((complex->complex)->complex)->bool)
     (s0:((complex->complex)->complex->complex)->bool)
     (M:((complex->complex)->complex->complex)->((complex->complex)->complex)
        ->((complex->complex)->complex)->int)
     (beta:((complex->complex)->complex)
           ->((complex->complex)->complex->complex)#bool)
     (n:((complex->complex)->complex)#bool->int).
     ~(N = 0) /\ FINITE B /\ B SUBSET gamma0_period_lattice N /\
     (!c:((complex->complex)->complex)->real.
        (!f. cusp_form 2 (congruence_subgroup_0 N) f
             ==> vsum B (\b. Cx(c b) * b f) = Cx(&0))
        ==> !b. b IN B ==> c b = &0) /\
     FINITE s0 /\ s0 SUBSET ring_carrier(gamma0_hecke_algebra N {}) /\
     (!t. t IN ring_carrier(gamma0_hecke_algebra N {})
          ==> ?r:((complex->complex)->complex->complex)->real.
                !f z. cusp_form 2 (congruence_subgroup_0 N) f /\
                    z IN upper_halfplane
                      ==> t f z = vsum s0 (\k. Cx(r k) * k f z)) /\
     (!k lam c f.
        k IN s0 /\
        (!g. cusp_form 2 (congruence_subgroup_0 N) g
             ==> lam g = vsum B (\b. Cx(c b) * b g)) /\
        cusp_form 2 (congruence_subgroup_0 N) f
        ==> lam (k f) =
            vsum B (\b'. Cx(sum B (\b. c b * real_of_int(M k b b'))) * b' f))
                /\
     (!j. j IN B ==> beta j IN s0 CROSS (:bool)) /\
     (!q. q IN s0 CROSS (:bool) ==> ?j. j IN B /\ beta j = q) /\
     (!j j'. j IN B /\ j' IN B /\ beta j = beta j' ==> j = j') /\
     ~(ring_det integer_ring B
         (\i j. isum B (\b. n(b,SND(beta j)) * M (FST(beta j)) b i)) = &0)
     ==> !s t. s IN ring_carrier(gamma0_hecke_algebra N {}) /\
               t IN ring_carrier(gamma0_hecke_algebra N {}) /\
               (!f. cusp_form 2 (congruence_subgroup_0 N) f
                    ==> vsum B (\b. Cx(real_of_int(n(b,T))) * b (s f)) +
                        vsum B (\b. Cx(real_of_int(n(b,F))) * b (t f)) =
                        Cx(&0))
               ==> !f z. cusp_form 2 (congruence_subgroup_0 N) f /\
                   z IN upper_halfplane
                         ==> s f z = Cx(&0) /\ t f z = Cx(&0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "rind")
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "span") (CONJUNCTS_THEN2 (LABEL_TAC "M")
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "det")))))))))))) THEN
  SUBGOAL_THEN
   `!p (r:((complex->complex)->complex->complex)->real)
      (h:(complex->complex)->complex->complex) (f:complex->complex).
      h IN ring_carrier(gamma0_hecke_algebra N {}) /\
      (!f z. cusp_form 2 (congruence_subgroup_0 N) f /\ z IN upper_halfplane
             ==> h f z = vsum (s0:((complex->complex)->complex->complex)->bool)
                              (\k. Cx(r k) * k f z)) /\
      cusp_form 2 (congruence_subgroup_0 N) f
      ==> vsum (B:((complex->complex)->complex)->bool)
            (\b. Cx(real_of_int((n:((complex->complex)->complex)#bool->int)
                                  (b,p))) * b (h f)) =
          vsum s0 (\k. Cx(r k) *
             vsum B (\b'. Cx(sum B (\b. real_of_int(n(b,p)) *
                real_of_int((M:((complex->complex)->complex->complex)
                              ->((complex->complex)->complex)
                              ->((complex->complex)->complex)->int) k b b'))) *
                          b' f))`
  (LABEL_TAC "Vk") THENL
   [REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "hr") ASSUME_TAC)) THEN
    SUBGOAL_THEN
     `(\g:complex->complex.
         vsum (B:((complex->complex)->complex)->bool)
          (\b. Cx(real_of_int((n:((complex->complex)->complex)#bool->int)
                                (b,p))) * b g))
      IN gamma0_period_lattice N`
    (LABEL_TAC "VL") THENL
     [MP_TAC(ISPECL [`N:num`; `B:((complex->complex)->complex)->bool`;
        `\b:(complex->complex)->complex. b`;
        `\b:(complex->complex)->complex.
           (n:((complex->complex)->complex)#bool->int)(b,p)`]
        GAMMA0_PERIOD_LATTICE_INT_VSUM) THEN
      BETA_TAC THEN REWRITE_TAC[GSYM SUBSET] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "VL" (fun vl ->
      MP_TAC(SPECL
       [`(h:(complex->complex)->complex->complex) f`;
        `\z. vsum (s0:((complex->complex)->complex->complex)->bool)
               (\k. Cx((r:((complex->complex)->complex->complex)->real) k) *
                    k (f:complex->complex) z)`]
       (CONJUNCT2(CONJUNCT2(BETA_RULE(MATCH_MP
          GAMMA0_PERIOD_LATTICE_LINEAR_UHP vl)))))) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [REWRITE_TAC[GSYM GAMMA0_HECKE_ALGEBRAK_TWO] THEN
        MATCH_MP_TAC(ISPECL [`N:num`; `2`; `{}:num->bool`]
          GAMMA0_HECKE_ALGEBRAK_CUSP) THEN
        REWRITE_TAC[GAMMA0_HECKE_ALGEBRAK_TWO; ARITH] THEN
        FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC CUSP_FORM_VSUM THEN ASM_REWRITE_TAC[] THEN
        X_GEN_TAC `k:(complex->complex)->complex->complex` THEN
        DISCH_TAC THEN BETA_TAC THEN REWRITE_TAC[ETA_AX] THEN
        REWRITE_TAC[GSYM GAMMA0_HECKE_ALGEBRAK_TWO] THEN
        MATCH_MP_TAC(ISPECL [`N:num`; `2`; `{}:num->bool`]
          GAMMA0_HECKE_ALGEBRAK_CUSP) THEN
        REWRITE_TAC[GAMMA0_HECKE_ALGEBRAK_TWO; ARITH] THEN
        FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
        FIRST_ASSUM ACCEPT_TAC;
        X_GEN_TAC `z:complex` THEN DISCH_TAC THEN BETA_TAC THEN
        USE_THEN "hr" MATCH_MP_TAC THEN CONJ_TAC THEN
        FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "VL" (fun vl ->
      MP_TAC(BETA_RULE(ISPECL
       [`N:num`;
        `\g:complex->complex.
           vsum (B:((complex->complex)->complex)->bool)
            (\b. Cx(real_of_int((n:((complex->complex)->complex)#bool->int)
                                  (b,p))) * b g)`;
        `s0:((complex->complex)->complex->complex)->bool`;
        `\k:(complex->complex)->complex->complex. k (f:complex->complex)`;
        `\k. Cx((r:((complex->complex)->complex->complex)->real) k)`]
       GAMMA0_PERIOD_LATTICE_VSUM_COMB))) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `k:(complex->complex)->complex->complex` THEN DISCH_TAC THEN
      REWRITE_TAC[GSYM GAMMA0_HECKE_ALGEBRAK_TWO] THEN
      MATCH_MP_TAC(ISPECL [`N:num`; `2`; `{}:num->bool`]
        GAMMA0_HECKE_ALGEBRAK_CUSP) THEN
      REWRITE_TAC[GAMMA0_HECKE_ALGEBRAK_TWO; ARITH] THEN
      FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
      FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC VSUM_EQ THEN
    X_GEN_TAC `k:(complex->complex)->complex->complex` THEN DISCH_TAC THEN
    BETA_TAC THEN AP_TERM_TAC THEN
    USE_THEN "M" (MP_TAC o BETA_RULE o SPECL
     [`k:(complex->complex)->complex->complex`;
      `\g:complex->complex.
         vsum (B:((complex->complex)->complex)->bool)
          (\b. Cx(real_of_int((n:((complex->complex)->complex)#bool->int)
                                (b,p))) * b g)`;
      `\b:(complex->complex)->complex.
         real_of_int((n:((complex->complex)->complex)#bool->int)(b,p))`;
      `f:complex->complex`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
   [`s:(complex->complex)->complex->complex`;
    `t:(complex->complex)->complex->complex`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "z0"))) THEN
  USE_THEN "span" (MP_TAC o SPEC `s:(complex->complex)->complex->complex`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `r1:((complex->complex)->complex->complex)->real` (LABEL_TAC "r1")) THEN
  USE_THEN "span" (MP_TAC o SPEC `t:(complex->complex)->complex->complex`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `r2:((complex->complex)->complex->complex)->real` (LABEL_TAC "r2")) THEN
  MP_TAC(ISPECL
   [`B:((complex->complex)->complex)->bool`;
    `s0:((complex->complex)->complex->complex)->bool`;
    `M:((complex->complex)->complex->complex)->((complex->complex)->complex)
       ->((complex->complex)->complex)->int`;
    `beta:((complex->complex)->complex)
          ->((complex->complex)->complex->complex)#bool`;
    `n:((complex->complex)->complex)#bool->int`;
    `\q:((complex->complex)->complex->complex)#bool.
       if SND q then (r1:((complex->complex)->complex->complex)->real)(FST q)
       else (r2:((complex->complex)->complex->complex)->real)(FST q)`]
   PAIR_FAMILY_INTEGER_DET_INJECTIVE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    X_GEN_TAC `i:(complex->complex)->complex` THEN DISCH_TAC THEN
    SIMP_TAC[SUM_CROSS_UNIV_BOOL; FST; SND; ASSUME
      `FINITE(s0:((complex->complex)->complex->complex)->bool)`] THEN
    USE_THEN "rind" (MP_TAC o BETA_RULE o SPEC
     `\b':(complex->complex)->complex.
        sum (s0:((complex->complex)->complex->complex)->bool)
         (\k. (r1:((complex->complex)->complex->complex)->real) k *
              sum (B:((complex->complex)->complex)->bool)
               (\b. real_of_int((n:((complex->complex)->complex)#bool->int)
                                  (b,T)) *
                    real_of_int((M:((complex->complex)->complex->complex)
                      ->((complex->complex)->complex)
                      ->((complex->complex)->complex)->int) k b b')) +
              (r2:((complex->complex)->complex->complex)->real) k *
              sum B (\b. real_of_int(n(b,F)) * real_of_int(M k b b')))`) THEN
    ANTS_TAC THENL
     [ALL_TAC;
      DISCH_THEN(MP_TAC o SPEC `i:(complex->complex)->complex`) THEN
      ASM_REWRITE_TAC[]] THEN
    X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN
    USE_THEN "z0" (fun z -> USE_THEN "Vk" (fun vk ->
      USE_THEN "r1" (fun r1 -> USE_THEN "r2" (fun r2 ->
      let cf = ASSUME `cusp_form 2 (congruence_subgroup_0 N) f` in
      MP_TAC(REWRITE_RULE
       [MP (SPECL [`T`; `r1:((complex->complex)->complex->complex)->real`;
                   `s:(complex->complex)->complex->complex`;
                   `f:complex->complex`] vk)
           (CONJ (ASSUME `(s:(complex->complex)->complex->complex) IN
                    ring_carrier(gamma0_hecke_algebra N {})`) (CONJ r1 cf));
        MP (SPECL [`F`; `r2:((complex->complex)->complex->complex)->real`;
                   `t:(complex->complex)->complex->complex`;
                   `f:complex->complex`] vk)
           (CONJ (ASSUME `(t:(complex->complex)->complex->complex) IN
                    ring_carrier(gamma0_hecke_algebra N {})`) (CONJ r2 cf))]
       (MATCH_MP z cf)))))) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [GSYM VSUM_CX] THEN
    REWRITE_TAC[CX_ADD; CX_MUL] THEN
    SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; GSYM VSUM_COMPLEX_RMUL; GSYM VSUM_ADD;
             ASSUME `FINITE(B:((complex->complex)->complex)->bool)`;
             ASSUME
              `FINITE(s0:((complex->complex)->complex->complex)->bool)`] THEN
    GEN_REWRITE_TAC LAND_CONV [MATCH_MP VSUM_SWAP (CONJ
      (ASSUME `FINITE(B:((complex->complex)->complex)->bool)`)
      (ASSUME `FINITE(s0:((complex->complex)->complex->complex)->bool)`))] THEN
    BETA_TAC THEN MATCH_MP_TAC VSUM_EQ THEN
    X_GEN_TAC `k:(complex->complex)->complex->complex` THEN DISCH_TAC THEN
    BETA_TAC THEN MATCH_MP_TAC VSUM_EQ THEN
    X_GEN_TAC `b:(complex->complex)->complex` THEN DISCH_TAC THEN
    BETA_TAC THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "R0" o BETA_RULE) THEN
  MAP_EVERY X_GEN_TAC [`f:complex->complex`; `z:complex`] THEN STRIP_TAC THEN
  USE_THEN "r1" (fun th -> REWRITE_TAC[MATCH_MP th (CONJ
    (ASSUME `cusp_form 2 (congruence_subgroup_0 N) f`)
    (ASSUME `(z:complex) IN upper_halfplane`))]) THEN
  USE_THEN "r2" (fun th -> REWRITE_TAC[MATCH_MP th (CONJ
    (ASSUME `cusp_form 2 (congruence_subgroup_0 N) f`)
    (ASSUME `(z:complex) IN upper_halfplane`))]) THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN CONJ_TAC THEN
  MATCH_MP_TAC VSUM_EQ_0 THEN
  X_GEN_TAC `k:(complex->complex)->complex->complex` THEN DISCH_TAC THEN
  BETA_TAC THEN
  USE_THEN "R0" (fun th ->
    MP_TAC(SPEC `(k:(complex->complex)->complex->complex,T)` th) THEN
    MP_TAC(SPEC `(k:(complex->complex)->complex->complex,F)` th)) THEN
  REWRITE_TAC[IN_CROSS; IN_UNIV; FST; SND; ASSUME
    `(k:(complex->complex)->complex->complex) IN s0`] THEN
  SIMP_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0]);;

(* ------------------------------------------------------------------------- *)
(* The pair (v, w) and d in functional form.                                 *)
(* ------------------------------------------------------------------------- *)

let GAMMA0_PERIOD_LATTICE_HECKE_PAIR_EXISTS = prove
 (`!N. ~(N = 0)
       ==> ?(v:(complex->complex)->complex) (w:(complex->complex)->complex) d.
             v IN gamma0_period_lattice N /\ w IN gamma0_period_lattice N /\
             ~(d = 0) /\
             (!x. x IN gamma0_period_lattice N
                  ==> ?s t. s IN ring_carrier(gamma0_hecke_algebra N {}) /\
                            t IN ring_carrier(gamma0_hecke_algebra N {}) /\
                            !f. cusp_form 2 (congruence_subgroup_0 N) f
                                ==> Cx(&d) * x f = v (s f) + w (t f)) /\
             (!s t. s IN ring_carrier(gamma0_hecke_algebra N {}) /\
                    t IN ring_carrier(gamma0_hecke_algebra N {}) /\
                    (!f. cusp_form 2 (congruence_subgroup_0 N) f
                         ==> v (s f) + w (t f) = Cx(&0))
                    ==> !f z. cusp_form 2 (congruence_subgroup_0 N) f /\
                        z IN upper_halfplane
                              ==> s f z = Cx(&0) /\ t f z = Cx(&0))`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `N:num`
   MODULAR_EXISTS_BASIS_PERIOD_LATTICE_LINEAR_INDEPENDENT_REAL_SPAN_EQ_TOP)
  THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:((complex->complex)->complex)->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "icoord")
        (CONJUNCTS_THEN2 (LABEL_TAC "rind") (LABEL_TAC "span")))))) THEN
  MP_TAC(SPECL [`N:num`; `B:((complex->complex)->complex)->bool`]
    GAMMA0_PERIOD_BASIS_CARD_EQ_TWICE_FDIM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(SPEC `N:num` GAMMA0_HECKE_ALGEBRA_EXISTS_REAL_BASIS) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `s0:((complex->complex)->complex->complex)->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 (LABEL_TAC "ind") (LABEL_TAC "hspan")))))) THEN
  SUBGOAL_THEN
   `!f g a. cusp_form 2 (congruence_subgroup_0 N) f /\
       cusp_form 2 (congruence_subgroup_0 N) g
            ==> qcoefficient (&1) (\z. f z + g z) 1 =
                qcoefficient (&1) f 1 + qcoefficient (&1) g 1 /\
                qcoefficient (&1) (\z. a * f z) 1 = a * qcoefficient (&1) f 1`
  (LABEL_TAC "qlin") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`2`; `N:num`; `f:complex->complex`; `g:complex->complex`]
      QCOEFF_GAMMA0_ADD) THEN
    MP_TAC(ISPECL [`2`; `N:num`; `a:complex`; `f:complex->complex`]
      QCOEFF_GAMMA0_CMUL) THEN
    ASM_SIMP_TAC[CUSP_FORM_IMP_MODULAR_FORM];
    ALL_TAC] THEN
  USE_THEN "span" (MP_TAC o BETA_RULE o
    SPEC `\f:complex->complex. qcoefficient (&1) f 1`) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "qlin" ACCEPT_TAC;
      REPEAT STRIP_TAC THEN AP_THM_TAC THEN
      MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `c1:((complex->complex)->complex)->real`
      (LABEL_TAC "c1"))] THEN
  USE_THEN "span" (MP_TAC o BETA_RULE o
    SPEC `\f:complex->complex. ii * qcoefficient (&1) f 1`) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC
       [`f:complex->complex`; `g:complex->complex`; `a:complex`] THEN
      DISCH_TAC THEN USE_THEN "qlin" (MP_TAC o SPECL
        [`f:complex->complex`; `g:complex->complex`; `a:complex`]) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC) THEN
      CONV_TAC COMPLEX_RING;
      REPEAT STRIP_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN
      MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `c2:((complex->complex)->complex)->real`
      (LABEL_TAC "c2"))] THEN
  SUBGOAL_THEN
   `!k. k IN s0
        ==> ?m:((complex->complex)->complex)->((complex->complex)->complex)
               ->int.
              !lam c f.
                (!g. cusp_form 2 (congruence_subgroup_0 N) g
                     ==> lam g = vsum B (\b. Cx(c b) * b g)) /\
                cusp_form 2 (congruence_subgroup_0 N) f
                ==> lam (k f) =
                    vsum B (\b'. Cx(sum B (\b. c b * real_of_int(m b b'))) *
                                 b' f)`
  MP_TAC THENL
   [X_GEN_TAC `k:(complex->complex)->complex->complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`N:num`; `B:((complex->complex)->complex)->bool`;
                   `k:(complex->complex)->complex->complex`]
      GAMMA0_PERIOD_BASIS_HECKE_INTEGER_MATRIX) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
      FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(X_CHOOSE_THEN
        `m:((complex->complex)->complex)->((complex->complex)->complex)->int`
        (CONJUNCTS_THEN2 (K ALL_TAC) ASSUME_TAC)) THEN
      EXISTS_TAC
        `m:((complex->complex)->complex)->((complex->complex)->complex)->int`
      THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  DISCH_THEN(X_CHOOSE_THEN
    `M:((complex->complex)->complex->complex)->((complex->complex)->complex)
       ->((complex->complex)->complex)->int` (LABEL_TAC "M")) THEN
  SUBGOAL_THEN
   `!k lam c f.
      k IN (s0:((complex->complex)->complex->complex)->bool) /\
      (!g. cusp_form 2 (congruence_subgroup_0 N) g
           ==> lam g = vsum (B:((complex->complex)->complex)->bool)
                         (\b. Cx(c b) * b g)) /\
      cusp_form 2 (congruence_subgroup_0 N) f
      ==> lam (k f) =
          vsum B (\b'. Cx(sum B (\b. c b *
            real_of_int((M:((complex->complex)->complex->complex)
              ->((complex->complex)->complex)->((complex->complex)->complex)
              ->int) k b b'))) * b' f)`
  (LABEL_TAC "M7") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "M" (fun th -> MATCH_MP_TAC(MATCH_MP th
      (ASSUME `(k:(complex->complex)->complex->complex) IN s0`))) THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`N:num`; `B:((complex->complex)->complex)->bool`;
    `s0:((complex->complex)->complex->complex)->bool`;
    `\j:((complex->complex)->complex->complex)#bool.
     \b':(complex->complex)->complex.
       sum (B:((complex->complex)->complex)->bool)
        (\b. (if SND j then (c1:((complex->complex)->complex)->real) b
              else (c2:((complex->complex)->complex)->real) b) *
             real_of_int((M:((complex->complex)->complex->complex)
               ->((complex->complex)->complex)->((complex->complex)->complex)
               ->int) (FST j) b b'))`]
    GAMMA0_HECKE_QCOEFF_ONE_REAL_COORDS_INDEPENDENT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    BETA_TAC THEN REWRITE_TAC[FST; SND] THEN
    MAP_EVERY X_GEN_TAC
     [`k:(complex->complex)->complex->complex`; `f:complex->complex`] THEN
    STRIP_TAC THEN
    USE_THEN "M" (fun mth -> USE_THEN "c1" (fun c1th -> USE_THEN "c2"
     (fun c2th ->
      let th = MATCH_MP mth
        (ASSUME `(k:(complex->complex)->complex->complex) IN s0`) in
      let cf = ASSUME `cusp_form 2 (congruence_subgroup_0 N) f` in
      CONJ_TAC THENL
       [ACCEPT_TAC(MP (BETA_RULE(SPECL
         [`\g:complex->complex. qcoefficient (&1) g 1`;
          `c1:((complex->complex)->complex)->real`;
          `f:complex->complex`] th)) (CONJ c1th cf));
        ACCEPT_TAC(MP (BETA_RULE(SPECL
         [`\g:complex->complex. ii * qcoefficient (&1) g 1`;
          `c2:((complex->complex)->complex)->real`;
          `f:complex->complex`] th)) (CONJ c2th cf))])));
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "uind" o BETA_RULE) THEN
  MP_TAC(ISPECL
   [`B:((complex->complex)->complex)->bool`;
    `s0:((complex->complex)->complex->complex)->bool`;
    `M:((complex->complex)->complex->complex)->((complex->complex)->complex)
       ->((complex->complex)->complex)->int`;
    `c1:((complex->complex)->complex)->real`;
    `c2:((complex->complex)->complex)->real`]
    PAIR_FAMILY_INTEGER_POINT_DET_NONZERO) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    SIMP_TAC[CARD_CROSS; FINITE_BOOL; CARD_BOOL; ASSUME
      `FINITE(s0:((complex->complex)->complex->complex)->bool)`] THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `beta:((complex->complex)->complex)
          ->((complex->complex)->complex->complex)#bool`
    (X_CHOOSE_THEN `n:((complex->complex)->complex)#bool->int`
      STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC
   `\g:complex->complex. vsum (B:((complex->complex)->complex)->bool)
      (\b. Cx(real_of_int((n:((complex->complex)->complex)#bool->int)(b,T))) *
           b g)` THEN
  EXISTS_TAC
   `\g:complex->complex. vsum (B:((complex->complex)->complex)->bool)
      (\b. Cx(real_of_int((n:((complex->complex)->complex)#bool->int)(b,F))) *
           b g)` THEN
  EXISTS_TAC
   `num_of_int(abs(ring_det integer_ring
      (B:((complex->complex)->complex)->bool)
      (\i j. isum B (\b. (n:((complex->complex)->complex)#bool->int)
                           (b,SND((beta:((complex->complex)->complex)
                        ->((complex->complex)->complex->complex)#bool) j)) *
                         (M:((complex->complex)->complex->complex)
                           ->((complex->complex)->complex)
                           ->((complex->complex)->complex)->int)
                         (FST(beta j)) b i))))` THEN
  BETA_TAC THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`N:num`; `B:((complex->complex)->complex)->bool`;
      `\b:(complex->complex)->complex. b`;
      `\b:(complex->complex)->complex.
         (n:((complex->complex)->complex)#bool->int)(b,T)`]
      GAMMA0_PERIOD_LATTICE_INT_VSUM) THEN
    BETA_TAC THEN REWRITE_TAC[GSYM SUBSET] THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`N:num`; `B:((complex->complex)->complex)->bool`;
      `\b:(complex->complex)->complex. b`;
      `\b:(complex->complex)->complex.
         (n:((complex->complex)->complex)#bool->int)(b,F)`]
      GAMMA0_PERIOD_LATTICE_INT_VSUM) THEN
    BETA_TAC THEN REWRITE_TAC[GSYM SUBSET] THEN ASM_REWRITE_TAC[];
    SIMP_TAC[GSYM INT_OF_NUM_EQ; INT_OF_NUM_OF_INT; INT_ABS_POS;
             INT_ABS_ZERO] THEN
    FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `x:(complex->complex)->complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`N:num`; `B:((complex->complex)->complex)->bool`;
      `s0:((complex->complex)->complex->complex)->bool`;
      `M:((complex->complex)->complex->complex)->((complex->complex)->complex)
         ->((complex->complex)->complex)->int`;
      `beta:((complex->complex)->complex)
            ->((complex->complex)->complex->complex)#bool`;
      `n:((complex->complex)->complex)#bool->int`]
      GAMMA0_PERIOD_LATTICE_HECKE_PAIR_SPAN) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> MP_TAC(MATCH_MP th
      (ASSUME `(x:(complex->complex)->complex) IN
               gamma0_period_lattice N`))) THEN
    REWRITE_TAC[GSYM int_of_num_th] THEN
    SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS];
    MP_TAC(ISPECL
     [`N:num`; `B:((complex->complex)->complex)->bool`;
      `s0:((complex->complex)->complex->complex)->bool`;
      `M:((complex->complex)->complex->complex)->((complex->complex)->complex)
         ->((complex->complex)->complex)->int`;
      `beta:((complex->complex)->complex)
            ->((complex->complex)->complex->complex)#bool`;
      `n:((complex->complex)->complex)#bool->int`]
      GAMMA0_PERIOD_LATTICE_HECKE_PAIR_INJECTIVE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Powers in the period lattice group are integer multiples.                 *)
(* ------------------------------------------------------------------------- *)

let GAMMA0_PERIOD_LATTICE_GROUP_POW = prove
 (`!N (x:(complex->complex)->complex) n.
     group_pow (gamma0_period_lattice_group N) x n = \f. Cx(&n) * x f`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[group_pow; GAMMA0_PERIOD_LATTICE_GROUP] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN BETA_TAC THEN GEN_TAC THEN
  REWRITE_TAC[COMPLEX_MUL_LZERO; GSYM REAL_OF_NUM_SUC; CX_ADD] THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* Group form: d . x = s v + t w in the period lattice group, and s v + t w  *)
(* = 0 only when s and t act as zero.                                        *)
(* ------------------------------------------------------------------------- *)

let MODULAR_EXISTS_NSMUL_EQ_SMUL_ADD_SMUL_PERIOD_LATTICE = prove
 (`!N. ~(N = 0)
       ==> ?v w d.
             v IN group_carrier(gamma0_period_lattice_group N) /\
             w IN group_carrier(gamma0_period_lattice_group N) /\
             ~(d = 0) /\
             (!x. x IN group_carrier(gamma0_period_lattice_group N)
                  ==> ?s t. s IN ring_carrier(gamma0_hecke_algebra N {}) /\
                            t IN ring_carrier(gamma0_hecke_algebra N {}) /\
                            group_pow (gamma0_period_lattice_group N) x d =
                            group_mul (gamma0_period_lattice_group N)
                              (gamma0_period_lattice_hecke_end N s v)
                              (gamma0_period_lattice_hecke_end N t w)) /\
             (!s t. s IN ring_carrier(gamma0_hecke_algebra N {}) /\
                    t IN ring_carrier(gamma0_hecke_algebra N {}) /\
                    group_mul (gamma0_period_lattice_group N)
                      (gamma0_period_lattice_hecke_end N s v)
                      (gamma0_period_lattice_hecke_end N t w) =
                    group_id (gamma0_period_lattice_group N)
                    ==> (!x. x IN group_carrier(gamma0_period_lattice_group N)
                             ==> gamma0_period_lattice_hecke_end N s x =
                                 group_id (gamma0_period_lattice_group N)) /\
                        (!x. x IN group_carrier(gamma0_period_lattice_group N)
                             ==> gamma0_period_lattice_hecke_end N t x =
                                 group_id (gamma0_period_lattice_group N)))`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `N:num` GAMMA0_PERIOD_LATTICE_HECKE_PAIR_EXISTS) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `v0:(complex->complex)->complex`
   (X_CHOOSE_THEN `w0:(complex->complex)->complex`
   (X_CHOOSE_THEN `d:num`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "sp")
       (LABEL_TAC "inj")))))))) THEN
  SUBGOAL_THEN
   `!(h:(complex->complex)->complex->complex) f.
      h IN ring_carrier(gamma0_hecke_algebra N {})
      ==> cusp_form 2 (congruence_subgroup_0 N) (h f)`
  (LABEL_TAC "hc") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`N:num`; `2`; `{}:num->bool`;
      `h:(complex->complex)->complex->complex`; `f:complex->complex`]
      GAMMA0_HECKE_ALGEBRAK_CUSP) THEN
    ASM_REWRITE_TAC[GAMMA0_HECKE_ALGEBRAK_TWO; ARITH];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(h:(complex->complex)->complex->complex) x f.
      h IN ring_carrier(gamma0_hecke_algebra N {}) /\
      (!f z. cusp_form 2 (congruence_subgroup_0 N) f /\ z IN upper_halfplane
       ==> h f z = Cx(&0)) /\
      x IN gamma0_period_lattice N /\ cusp_form 2 (congruence_subgroup_0 N) f
      ==> x (h f) = Cx(&0)`
  (LABEL_TAC "zx") THENL
   [REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "h0")
      (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
    MP_TAC(ISPECL [`N:num`; `x:(complex->complex)->complex`]
      GAMMA0_PERIOD_LATTICE_LINEAR_UHP) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
      (CONJUNCTS_THEN2 (LABEL_TAC "sc") (LABEL_TAC "ue"))) THEN
    SUBGOAL_THEN `cusp_form 2 (congruence_subgroup_0 N)
      ((h:(complex->complex)->complex->complex) f)` ASSUME_TAC THENL
     [USE_THEN "hc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `(x:(complex->complex)->complex)
        (\z. Cx(&0) * (h:(complex->complex)->complex->complex) f z)` THEN
    CONJ_TAC THENL
     [USE_THEN "ue" MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC CUSP_FORM_CMUL THEN REWRITE_TAC[ETA_AX] THEN
        FIRST_ASSUM ACCEPT_TAC;
        REPEAT STRIP_TAC THEN BETA_TAC THEN REWRITE_TAC[COMPLEX_MUL_LZERO] THEN
        USE_THEN "h0" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      USE_THEN "sc" (fun th -> REWRITE_TAC[MATCH_MP th
        (ASSUME `cusp_form 2 (congruence_subgroup_0 N)
                  ((h:(complex->complex)->complex->complex) f)`)]) THEN
      REWRITE_TAC[COMPLEX_MUL_LZERO]];
    ALL_TAC] THEN
  EXISTS_TAC `\f. if cusp_form 2 (congruence_subgroup_0 N) f
                  then (v0:(complex->complex)->complex) f else Cx(&0)` THEN
  EXISTS_TAC `\f. if cusp_form 2 (congruence_subgroup_0 N) f
                  then (w0:(complex->complex)->complex) f else Cx(&0)` THEN
  EXISTS_TAC `d:num` THEN
  ASM_SIMP_TAC[GAMMA0_PERIOD_LATTICE_RESTRICT] THEN
  REWRITE_TAC[GAMMA0_PERIOD_LATTICE_GROUP_POW; GAMMA0_PERIOD_LATTICE_GROUP;
              gamma0_period_lattice_hecke_end; IN_ELIM_THM; FUN_EQ_THM] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:(complex->complex)->complex` THEN STRIP_TAC THEN
    USE_THEN "sp" (MP_TAC o SPEC `x:(complex->complex)->complex`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `s:(complex->complex)->complex->complex` THEN
    MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `t:(complex->complex)->complex->complex` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `f:complex->complex` THEN
    ASM_CASES_TAC `cusp_form 2 (congruence_subgroup_0 N) f` THENL
     [ASM_REWRITE_TAC[] THEN BETA_TAC THEN
      USE_THEN "hc" (fun th -> REWRITE_TAC[MATCH_MP th
        (ASSUME `(s:(complex->complex)->complex->complex) IN
                 ring_carrier(gamma0_hecke_algebra N {})`); MATCH_MP th
        (ASSUME `(t:(complex->complex)->complex->complex) IN
                 ring_carrier(gamma0_hecke_algebra N {})`)]) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      SUBGOAL_THEN `(x:(complex->complex)->complex) f = Cx(&0)`
      SUBST1_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_ADD_LID]];
    MAP_EVERY X_GEN_TAC
     [`s:(complex->complex)->complex->complex`;
      `t:(complex->complex)->complex->complex`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "feq"))) THEN
    USE_THEN "inj" (MP_TAC o SPECL
     [`s:(complex->complex)->complex->complex`;
      `t:(complex->complex)->complex->complex`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `f:complex->complex` THEN
      DISCH_TAC THEN USE_THEN "feq" (MP_TAC o SPEC `f:complex->complex`) THEN
      BETA_TAC THEN
      REWRITE_TAC[ASSUME `cusp_form 2 (congruence_subgroup_0 N) f`] THEN
      BETA_TAC THEN
      USE_THEN "hc" (fun th -> REWRITE_TAC[MATCH_MP th
        (ASSUME `(s:(complex->complex)->complex->complex) IN
                 ring_carrier(gamma0_hecke_algebra N {})`); MATCH_MP th
        (ASSUME `(t:(complex->complex)->complex->complex) IN
                 ring_carrier(gamma0_hecke_algebra N {})`)]);
      DISCH_THEN(LABEL_TAC "st0")] THEN
    CONJ_TAC THEN X_GEN_TAC `x:(complex->complex)->complex` THEN
    STRIP_TAC THEN X_GEN_TAC `f:complex->complex` THEN BETA_TAC THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    USE_THEN "zx" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[]]);;

prioritize_real();;

the_interface := modcurve_periodlatticefree_saved_interface;;
