(* ========================================================================== *)
(* A basis of the weight 2 cusp forms on Gamma0(N) on which the Hecke         *)
(* operators T_l (l prime, l not dividing N) and U_q (q prime, q dividing N)  *)
(* act by rational matrices: GAMMA0_EXISTS_BASIS_HECKE_RATIONAL.             *)
(* Proof: the integral structure of S_2(Gamma0(N))                            *)
(* (GAMMA0_INTEGRAL_STRUCTURE_TWO with the genus formula bound) gives a       *)
(* finite spanning family of cusp forms with integer q-coefficients; a        *)
(* subfamily of minimal size spanning the same functions is linearly          *)
(* independent on the upper half plane                                        *)
(* (FINITE_FUNCTIONS_INDEPENDENT_SPANNING_SUBSET); by the q-expansion         *)
(* principle its q-coefficient sequences are independent, so a cusp form with *)
(* rational q-coefficients has rational coordinates                           *)
(* (RATIONAL_COORDS_INDEPENDENT_SEQUENCES); T_l and U_q keep cusp forms       *)
(* (heckeops) and map integer q-coefficients to integer ones                  *)
(* (HECKE_QCOEFF_GAMMA0, MODULAR_FORM_QCOEFF_UOP).                            *)
(* ========================================================================== *)

needs "Library/isum.ml";;
needs "Library/binomial.ml";;
needs "Library/iter.ml";;
needs "Library/prime.ml";;
needs "Library/pocklington.ml";;
needs "Library/wo.ml";;
needs "Library/card.ml";;
needs "Library/ringtheory.ml";;
needs "Library/frag.ml";;
needs "Library/grouptheory.ml";;
needs "Library/products.ml";;
needs "Library/floor.ml";;
needs "Multivariate/misc.ml";;
needs "Multivariate/metric.ml";;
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
needs "Multivariate/realanalysis.ml";;
needs "Multivariate/moretop.ml";;
needs "Multivariate/cauchy.ml";;
needs "Multivariate/gamma.ml";;
needs "Library/agm.ml";;
needs "Library/multiplicative.ml";;
needs "Examples/mangoldt.ml";;
needs "100/dirichlet.ml";;
needs "Library/ring_groups.ml";;
needs "Library/integer.ml";;
needs "100/sqrt.ml";;
needs "Multivariate/lpspaces.ml";;
needs "100/fourier.ml";;
needs "Multivariate/complex_ring.ml";;
needs "Library/modules.ml";;
needs "Library/group_cohomology.ml";;
needs "Library/ring_det.ml";;
needs "Library/fieldtheory.ml";;
needs "Library/vectorspaces.ml";;
needs "Library/pidmodules.ml";;
needs "ANT/integral.ml";;
needs "ANT/ideal_arith.ml";;
needs "ANT/algmisc.ml";;
needs "ANT/dedekind.ml";;
needs "ANT/dedekind_struct.ml";;
needs "ANT/dedekind_local.ml";;
needs "ANT/dedekind_valuation.ml";;
needs "ANT/valuation_ring.ml";;
needs "ANT/ideal_norm.ml";;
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
needs "FLT/mf_intstructtwo.ml";;
needs "FLT/mf_genuslb.ml";;
needs "FLT/mf_heckealgebra.ml";;
needs "FLT/mf_level.ml";;
needs "FLT/mf_arith.ml";;

let mf_heckeratbasis_saved_interface = !the_interface;;
prioritize_num();;

let RATIONAL_COORDS_INDEPENDENT_SEQUENCES = prove
 (`!B:A->bool.
     FINITE B
     ==> !(a:A->num->complex) (c:A->complex).
           (!f. f IN B ==> !n. ?r. rational r /\ a f n = Cx r) /\
           (!d. (!n. vsum B (\f. d f * a f n) = Cx(&0))
                ==> !f. f IN B ==> d f = Cx(&0)) /\
           (!n. ?r. rational r /\ vsum B (\f. c f * a f n) = Cx r)
           ==> !f. f IN B ==> ?r. rational r /\ c f = Cx r`,
  let csub = prove
   (`!x y. (?r. rational r /\ x = Cx r) /\ (?r. rational r /\ y = Cx r)
           ==> ?r. rational r /\ x - y = Cx r`,
    REPEAT STRIP_TAC THEN EXISTS_TAC `r - r':real` THEN
    ASM_SIMP_TAC[RATIONAL_SUB; CX_SUB])
  and cmul = prove
   (`!x y. (?r. rational r /\ x = Cx r) /\ (?r. rational r /\ y = Cx r)
           ==> ?r. rational r /\ x * y = Cx r`,
    REPEAT STRIP_TAC THEN EXISTS_TAC `r * r':real` THEN
    ASM_SIMP_TAC[RATIONAL_MUL; CX_MUL])
  and cdiv = prove
   (`!x y. (?r. rational r /\ x = Cx r) /\ (?r. rational r /\ y = Cx r)
           ==> ?r. rational r /\ x / y = Cx r`,
    REPEAT STRIP_TAC THEN EXISTS_TAC `r / r':real` THEN
    ASM_SIMP_TAC[RATIONAL_DIV; CX_DIV])
  and cvsum = prove
   (`!s:A->bool g. FINITE s /\ (!i. i IN s ==> ?r. rational r /\ g i = Cx r)
                   ==> ?r. rational r /\ vsum s g = Cx r`,
    REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
    REWRITE_TAC[SKOLEM_THM] THEN DISCH_THEN(X_CHOOSE_TAC `R:A->real`) THEN
    EXISTS_TAC `sum s (R:A->real)` THEN
    ASM_SIMP_TAC[RATIONAL_SUM; GSYM VSUM_CX] THEN
    MATCH_MP_TAC VSUM_EQ THEN ASM_SIMP_TAC[])
  and vsum_lin = prove
   (`!s:A->bool d x y k. FINITE s
       ==> vsum s (\f. d f * (x f - y f * k)) =
           vsum s (\f. d f * x f) - vsum s (\f. d f * y f) * k`,
    SIMP_TAC[COMPLEX_SUB_LDISTRIB; VSUM_SUB; COMPLEX_MUL_ASSOC;
             VSUM_COMPLEX_RMUL]) in
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[NOT_IN_EMPTY]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`f0:A`; `B:A->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  MAP_EVERY X_GEN_TAC [`a:A->num->complex`; `c:A->complex`] THEN
  ASM_SIMP_TAC[VSUM_CLAUSES; FORALL_IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "ind") (LABEL_TAC "crd"))) THEN
  SUBGOAL_THEN `?m:num. ~((a:A->num->complex) f0 m = Cx(&0))` STRIP_ASSUME_TAC
    THENL
   [USE_THEN "ind" (MP_TAC o SPEC `\f:A. if f IN B then Cx(&0) else Cx(&1)`)
     THEN
    REWRITE_TAC[ASSUME `~((f0:A) IN B)`; COMPLEX_MUL_LID; CX_INJ;
      REAL_OF_NUM_EQ;
                ARITH_EQ] THEN
    SUBGOAL_THEN
     `!n:num. vsum (B:A->bool)
               (\f:A. (if f IN B then Cx(&0) else Cx(&1)) *
                      (a:A->num->complex) f n) = Cx(&0)`
     (fun th -> REWRITE_TAC[th; COMPLEX_ADD_RID]) THENL
     [GEN_TAC THEN REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
      MATCH_MP_TAC VSUM_EQ_0 THEN SIMP_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0];
      MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `?r. rational r /\ (a:A->num->complex) f0 (m:num) = Cx r`
    ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REMOVE_THEN "ih" (MP_TAC o SPECL
   [`\(f:A) (n:num). (a:A->num->complex) f n -
                     a f (m:num) * (a (f0:A) n / a f0 m)`; `c:A->complex`]) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC csub THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC cmul THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC cdiv THEN ASM_SIMP_TAC[];
      X_GEN_TAC `d:A->complex` THEN SIMP_TAC[vsum_lin; ASSUME
        `FINITE(B:A->bool)`] THEN DISCH_TAC THEN
      USE_THEN "ind" (MP_TAC o SPEC
        `\f:A. if f IN (B:A->bool) then (d:A->complex) f
               else --(vsum B (\f. d f * (a:A->num->complex) f (m:num))) /
                    a (f0:A) m`) THEN
      REWRITE_TAC[ASSUME `~((f0:A) IN B)`] THEN
      SUBGOAL_THEN
       `!n. vsum (B:A->bool)
             (\f:A. (if f IN B then (d:A->complex) f
                     else --(vsum B (\f. d f * (a:A->num->complex) f (m:num))) /
                          a (f0:A) m) * a f n) =
            vsum B (\f. d f * a f n)`
       (fun th -> REWRITE_TAC[th]) THENL
       [GEN_TAC THEN MATCH_MP_TAC VSUM_EQ THEN SIMP_TAC[]; ALL_TAC] THEN
      ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
      X_GEN_TAC `n:num` THEN FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
      REWRITE_TAC[complex_div] THEN CONV_TAC COMPLEX_RING;
      X_GEN_TAC `n:num` THEN SIMP_TAC[vsum_lin; ASSUME `FINITE(B:A->bool)`] THEN
      SUBGOAL_THEN
       `vsum (B:A->bool) (\f:A. (c:A->complex) f * (a:A->num->complex) f
         (n:num)) -
        vsum B (\f. c f * a f (m:num)) * (a (f0:A) n / a f0 m) =
        (c f0 * a f0 n + vsum B (\f. c f * a f n)) -
        (c f0 * a f0 m + vsum B (\f. c f * a f m)) * (a f0 n / a f0 m)`
       SUBST1_TAC THENL
       [UNDISCH_TAC `~((a:A->num->complex) f0 (m:num) = Cx(&0))` THEN CONV_TAC
         COMPLEX_FIELD;
        MATCH_MP_TAC csub THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC cmul THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC cdiv THEN ASM_REWRITE_TAC[]]];
    DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(c:A->complex) (f0:A) =
      ((c f0 * (a:A->num->complex) f0 (m:num) + vsum (B:A->bool) (\f. c f * a f
        m)) -
                  vsum B (\f. c f * a f m)) / a f0 m`
     SUBST1_TAC THENL
     [UNDISCH_TAC `~((a:A->num->complex) f0 (m:num) = Cx(&0))` THEN CONV_TAC
       COMPLEX_FIELD;
      MATCH_MP_TAC cdiv THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC csub THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC cvsum THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC cmul THEN ASM_SIMP_TAC[]]]);;

let FINITE_FUNCTIONS_INDEPENDENT_SPANNING_SUBSET = prove
 (`!(U:A->bool) (B0:(A->complex)->bool).
     FINITE B0
     ==> ?B. B SUBSET B0 /\
             (!c. (!z. z IN U ==> vsum B (\f. c f * f z) = Cx(&0))
                  ==> !f. f IN B ==> c f = Cx(&0)) /\
             (!c0. ?c. !z. z IN U ==>
                     vsum B0 (\f. c0 f * f z) = vsum B (\f. c f * f z))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `?n:num B:(A->complex)->bool. B SUBSET (B0:(A->complex)->bool) /\
        CARD B = n /\
        (!c0:(A->complex)->complex. ?c:(A->complex)->complex.
           !z. z IN U ==>
                vsum B0 (\f. c0 f * f z) = vsum B (\f. c f * f z))`
   MP_TAC THENL
   [MAP_EVERY EXISTS_TAC
     [`CARD(B0:(A->complex)->bool)`; `B0:(A->complex)->bool`] THEN
    REWRITE_TAC[SUBSET_REFL] THEN MESON_TAC[];
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[num_WOP] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `B:(A->complex)->bool` STRIP_ASSUME_TAC) ASSUME_TAC)) THEN
  EXISTS_TAC `B:(A->complex)->bool` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `FINITE(B:(A->complex)->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_SUBSET]; ALL_TAC] THEN
  X_GEN_TAC `c:(A->complex)->complex` THEN DISCH_TAC THEN
  X_GEN_TAC `f1:A->complex` THEN DISCH_TAC THEN
  GEN_REWRITE_TAC I [TAUT `p <=> ~ ~p`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `CARD(B DELETE (f1:A->complex))`) THEN
  ASM_SIMP_TAC[CARD_DELETE; NOT_IMP] THEN CONJ_TAC THENL
   [MATCH_MP_TAC(ARITH_RULE `~((n:num) = 0) ==> n - 1 < n`) THEN
    EXPAND_TAC "n" THEN ASM_SIMP_TAC[CARD_EQ_0] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `B DELETE (f1:A->complex)` THEN
  ASM_SIMP_TAC[CARD_DELETE] THEN CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `c0:(A->complex)->complex` THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `d:(A->complex)->complex` o SPEC
   `c0:(A->complex)->complex`) THEN
  EXISTS_TAC `\f:A->complex. (d:(A->complex)->complex) f -
    d f1 * (c:(A->complex)->complex) f / c f1` THEN
  X_GEN_TAC `z:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `vsum (B DELETE (f1:A->complex))
         (\f. (d f - d f1 * c f / c f1) * f (z:A)) =
    vsum (B DELETE f1) (\f. d f * f z) -
    (d f1 / c f1) * vsum (B DELETE f1) (\f. c f * f z)`
   SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; GSYM VSUM_SUB; FINITE_DELETE] THEN
    MATCH_MP_TAC VSUM_EQ THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[complex_div] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  ASM_SIMP_TAC[VSUM_DELETE] THEN
  UNDISCH_TAC `~(c (f1:A->complex) = Cx(&0))` THEN
  CONV_TAC COMPLEX_FIELD);;

let GAMMA0_EXISTS_BASIS_HECKE_RATIONAL = prove
 (`!N. ~(N = 0)
       ==> ?B. FINITE B /\
           (!f. f IN B ==> cusp_form 2 (congruence_subgroup_0 N) f) /\
               (!c.
                (!z. z IN upper_halfplane ==> vsum B (\f. c f * f z) = Cx(&0))
                    ==> !f. f IN B ==> c f = Cx(&0)) /\
               (!g. cusp_form 2 (congruence_subgroup_0 N) g
                    ==> ?c. !z. z IN upper_halfplane
                        ==> g z = vsum B (\f. c f * f z)) /\
               (!l f. prime l /\ ~(l divides N) /\ f IN B
                      ==> ?c. (!h. h IN B ==> ?r. rational r /\ c h = Cx r) /\
                              !z. z IN upper_halfplane
                                  ==> hecke l 2 f z = vsum B (\h. c h * h z))
                                      /\
               (!q f. prime q /\ q divides N /\ f IN B
                      ==> ?c. (!h. h IN B ==> ?r. rational r /\ c h = Cx r) /\
                              !z. z IN upper_halfplane
                                  ==> uop q 2 f z = vsum B (\h. c h * h z))`,
  X_GEN_TAC `N:num` THEN DISCH_TAC THEN
  MP_TAC(SPEC `N:num` GAMMA0_INTEGRAL_STRUCTURE_TWO) THEN
  ASM_SIMP_TAC[GAMMA0_GENUS_FORMULA_LE_DIM_S2; gamma0_integral_structure] THEN
  DISCH_THEN(X_CHOOSE_THEN `B0:(complex->complex)->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`upper_halfplane`; `B0:(complex->complex)->bool`]
    FINITE_FUNCTIONS_INDEPENDENT_SPANNING_SUBSET) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:(complex->complex)->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `FINITE(B:(complex->complex)->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `!f. f IN B
      ==> cusp_form 2 (congruence_subgroup_0 N) f /\ zqexp f`
   ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!g:complex->complex. cusp_form 2 (congruence_subgroup_0 N) g
        ==> ?c:(complex->complex)->complex. !z. z IN upper_halfplane
            ==> g z = vsum (B:(complex->complex)->bool) (\f. c f * f z)`
   ASSUME_TAC THENL
   [X_GEN_TAC `g:complex->complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:complex->complex` o
      check (fun th -> is_forall(concl th) &&
             can (find_term ((=) `zqexp`)) (concl th) = false)) THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  (* the rational coordinates of a cusp form with rational q-coefficients *)
  SUBGOAL_THEN
   `!g:complex->complex. cusp_form 2 (congruence_subgroup_0 N) g /\
        (!n. ?r. rational r /\ qcoefficient (&1:real) g n = Cx r)
        ==> ?c. (!h. h IN B ==> ?r. rational r /\ c h = Cx r) /\
                !z. z IN upper_halfplane ==> g z = vsum B (\h. c h * h z)`
   ASSUME_TAC THENL
   [X_GEN_TAC `g:complex->complex` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:complex->complex`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC `c:(complex->complex)->complex`) THEN
    EXISTS_TAC `c:(complex->complex)->complex` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPEC `B:(complex->complex)->bool`
      RATIONAL_COORDS_INDEPENDENT_SEQUENCES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`\f:complex->complex. qcoefficient (&1:real) f`;
                               `c:(complex->complex)->complex`]) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_MESON_TAC[ZQEXP_QCOEFF; RATIONAL_INTEGER];
      X_GEN_TAC `d:(complex->complex)->complex` THEN DISCH_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[ETA_AX] THEN
      MP_TAC(ISPECL [`2:num`; `N:num`;
                     `\z. vsum B (\f:complex->complex. d f * f z)`]
        QCOEFF_ZERO_GAMMA0) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC MODULAR_FORM_VSUM THEN
        ASM_SIMP_TAC[CUSP_FORM_IMP_MODULAR_FORM; ETA_AX];
        MP_TAC(ISPECL [`2:num`; `N:num`; `\f:complex->complex. f`;
                       `d:(complex->complex)->complex`;
                       `B:(complex->complex)->bool`] QCOEFF_VSUM_GAMMA0) THEN
        ASM_SIMP_TAC[CUSP_FORM_IMP_MODULAR_FORM; ETA_AX]];
      X_GEN_TAC `n:num` THEN
      SUBGOAL_THEN `vsum B
          (\f:complex->complex. c f * qcoefficient (&1:real) f n) =
                    qcoefficient (&1:real) g n` (fun th -> ASM_REWRITE_TAC[th])
                    THEN
      MP_TAC(ISPECL [`2:num`; `N:num`; `\f:complex->complex. f`;
                     `c:(complex->complex)->complex`;
                     `B:(complex->complex)->bool`] QCOEFF_VSUM_GAMMA0) THEN
      ASM_SIMP_TAC[CUSP_FORM_IMP_MODULAR_FORM; ETA_AX] THEN
      DISCH_THEN(MP_TAC o C AP_THM `n:num`) THEN REWRITE_TAC[] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      AP_THM_TAC THEN MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
      REWRITE_TAC[] THEN
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC `B:(complex->complex)->bool` THEN ASM_SIMP_TAC[] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`l:num`; `f:complex->complex`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[ETA_AX] THEN
    SUBGOAL_THEN `~(l = 0) /\ coprime(l,N)` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[PRIME_0; PRIME_COPRIME_EQ]; ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[HECKEOPS_CUSP; HECKEOPS_HECKE]; ALL_TAC] THEN
    MP_TAC(ISPECL [`N:num`; `l:num`; `2:num`; `f:complex->complex`]
      HECKE_QCOEFF_GAMMA0) THEN
    ASM_SIMP_TAC[CUSP_FORM_IMP_MODULAR_FORM; ARITH_RULE `1 <= (2:num)`] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REWRITE_TAC[heckecoeff] THEN
    SUBGOAL_THEN `zqexp(f:complex->complex)` MP_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o REWRITE_RULE[SKOLEM_THM] o MATCH_MP ZQEXP_QCOEFF) THEN
    DISCH_THEN(X_CHOOSE_TAC `X:num->real`) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM CX_POW; GSYM CX_MUL; VSUM_CX; CX_INJ] THEN
    GEN_TAC THEN ONCE_REWRITE_TAC[CONJ_SYM] THEN REWRITE_TAC[UNWIND_THM1] THEN
    MATCH_MP_TAC RATIONAL_SUM THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[RATIONAL_MUL; RATIONAL_POW; RATIONAL_NUM; RATIONAL_INTEGER];
    MAP_EVERY X_GEN_TAC [`q:num`; `f:complex->complex`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[ETA_AX] THEN
    SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
     [ASM_SMT_TAC[PRIME_0]; ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[HECKEOPS_CUSP; HECKEOPS_UOP]; ALL_TAC] THEN
    MP_TAC(ISPECL
           [`2:num`; `congruence_subgroup_0 N`; `f:complex->complex`; `q:num`]
      MODULAR_FORM_QCOEFF_UOP) THEN
    ASM_SIMP_TAC[CUSP_FORM_IMP_MODULAR_FORM; CONGRUENCE_SUBGROUP_0_TRANSLATION;
                 ARITH_RULE `1 <= (2:num)`] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    SUBGOAL_THEN `zqexp(f:complex->complex)` MP_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP ZQEXP_QCOEFF) THEN
    MESON_TAC[RATIONAL_INTEGER]]);;

the_interface := mf_heckeratbasis_saved_interface;;
