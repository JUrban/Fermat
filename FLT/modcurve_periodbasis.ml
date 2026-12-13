(* ========================================================================= *)
(* A Z-basis of the Gamma_0(N) period lattice that is an R-basis of the      *)
(* C-linear functionals on weight-2 cusp forms (in HOL: the functionals that *)
(* respect equality on the upper half plane). The lattice is finitely        *)
(* generated and torsion-free (Gamma_0(N) is finitely generated), so it has  *)
(* a finite integer basis B; the integer coordinates of the periods are      *)
(* parabolic homomorphisms, so CARD B <= 2 * dim S2, and the real and        *)
(* imaginary parts of the periods of a basis of S2 are R-independent, so     *)
(* CARD B >= 2 * dim S2. Counting then gives R-independence and R-span.      *)
(* ========================================================================= *)

needs "Library/products.ml";;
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
needs "Multivariate/gamma.ml";;
needs "Library/agm.ml";;
needs "Library/multiplicative.ml";;
needs "Examples/mangoldt.ml";;
needs "100/dirichlet.ml";;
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
needs "Library/pidmodules.ml";;
needs "FLT/mf_group.ml";;
needs "FLT/mf_parhoms.ml";;
prioritize_complex();;
needs "FLT/curvecomplex.ml";;
needs "FLT/modcurve_jfibres.ml";;
needs "FLT/modcurve_diffqexp.ml";;
needs "FLT/modcurve_j1728places.ml";;
needs "FLT/modcurve_regdiffint.ml";;
needs "FLT/modcurve_unitseries.ml";;
needs "FLT/mf_parlattice.ml";;
needs "FLT/modcurve_x0genuslb.ml";;
prioritize_real();;
needs "FLT/mf_genuslb.ml";;
needs "FLT/mf_genusdim.ml";;
needs "FLT/cohperiodlattice.ml";;
needs "FLT/modcurve_periodalong.ml";;
prioritize_complex();;
needs "FLT/modcurve_abelfibre.ml";;

let modcurve_periodbasis_saved_interface = !the_interface;;

prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Real linear algebra for finite families                                   *)
(* ------------------------------------------------------------------------- *)

let REAL_LIN_DEP_FINITE_SET = prove
 (`!(K:A->bool) (J:B->bool) (v:B->A->real).
        FINITE K /\ FINITE J /\ CARD K < CARD J
        ==> ?c. (?j. j IN J /\ ~(c j = &0)) /\
                !k. k IN K ==> sum J (\j. c j * v j k) = &0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`K:A->bool`; `J:B->bool`;
                 `\j k. Cx((v:B->A->real) j k)`] LIN_DEP_FINITE_SET) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:B->complex` (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `j0:B` STRIP_ASSUME_TAC) ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `!k:A. k IN K
          ==> sum J (\j:B. Re(c j) * v j k) = &0 /\
              sum J (\j:B. Im(c j) * v j k) = &0`
  ASSUME_TAC THENL
   [X_GEN_TAC `k:A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `k:A`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> MP_TAC(AP_TERM `Re` th) THEN
                         MP_TAC(AP_TERM `Im` th)) THEN
    ASM_SIMP_TAC[RE_VSUM; IM_VSUM; RE_CX; IM_CX] THEN
    ONCE_REWRITE_TAC[COMPLEX_MUL_SYM] THEN
    REWRITE_TAC[RE_MUL_CX; IM_MUL_CX] THEN
    SIMP_TAC[REAL_MUL_SYM];
    ALL_TAC] THEN
  ASM_CASES_TAC `?j:B. j IN J /\ ~(Re(c j) = &0)` THENL
   [EXISTS_TAC `\j:B. Re(c j)` THEN ASM_SIMP_TAC[];
    EXISTS_TAC `\j:B. Im(c j)` THEN CONJ_TAC THENL
     [EXISTS_TAC `j0:B` THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `~(c (j0:B) = Cx(&0))` THEN
      REWRITE_TAC[COMPLEX_EQ; RE_CX; IM_CX] THEN ASM_SMT_TAC[];
      ASM_SIMP_TAC[]]]);;

let REAL_SPAN_INDEPENDENT_CARD_LE = prove
 (`!(X:C->bool) (M:A->bool) (J:B->bool) (H:A->C->real) (psi:B->C->real)
    (L:A->B->real).
        FINITE M /\ FINITE J /\
        (!m x. m IN M /\ x IN X ==> H m x = sum J (\i. L m i * psi i x)) /\
        (!d. (!x. x IN X ==> sum M (\m. d m * H m x) = &0)
             ==> !m. m IN M ==> d m = &0)
        ==> CARD M <= CARD J`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`J:B->bool`; `M:A->bool`; `L:A->B->real`]
    REAL_LIN_DEP_FINITE_SET) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:A->real` (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `m0:A` STRIP_ASSUME_TAC) (LABEL_TAC "sz"))) THEN
  SUBGOAL_THEN `!x:C. x IN X ==> sum M (\m:A. d m * H m x) = &0`
    (fun th -> ASM_SMT_TAC[th]) THEN
  X_GEN_TAC `x:C` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `sum M (\m:A. d m * H m (x:C)) =
    sum M (\m. sum J (\i:B. (d m * L m i) * psi i x))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `m:A` THEN DISCH_TAC THEN BETA_TAC THEN
    SUBGOAL_THEN `(H:A->C->real) m x = sum J (\i:B. L m i * psi i x)`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM(fun th -> MATCH_MP_TAC th THEN ASM_REWRITE_TAC[] THEN
                              NO_TAC);
      REWRITE_TAC[GSYM SUM_LMUL; REAL_MUL_ASSOC]];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`\(m:A) (i:B). (d m * L m i) * (psi:B->C->real) i x`;
    `M:A->bool`; `J:B->bool`] SUM_SWAP)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC SUM_EQ_0 THEN X_GEN_TAC `i:B` THEN DISCH_TAC THEN
  REWRITE_TAC[SUM_RMUL] THEN USE_THEN "sz" (fun th ->
    SIMP_TAC[th; ASSUME `(i:B) IN J`; REAL_MUL_LZERO]));;

let SUM_CROSS_UNIV_BOOL = prove
 (`!E (g:A#bool->real).
        FINITE E ==> sum (E CROSS (:bool)) g = sum E (\f. g(f,T) + g(f,F))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!h:bool->real. sum (:bool) h = h T + h F` ASSUME_TAC THENL
   [GEN_TAC THEN SUBGOAL_THEN `(:bool) = T INSERT {F}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_UNIV; IN_INSERT; NOT_IN_EMPTY] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`T`; `h:bool->real`; `{F}`] (CONJUNCT2 SUM_CLAUSES)) THEN
    REWRITE_TAC[FINITE_SING; IN_SING; SUM_SING];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`E:A->bool`; `\x:A. (:bool)`;
                 `\(x:A) (y:bool). (g:A#bool->real)(x,y)`] SUM_SUM_PRODUCT) THEN
  ASM_REWRITE_TAC[FINITE_BOOL] THEN
  REWRITE_TAC[GSYM CROSS; PAIRED_ETA_THM] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Finite generation of Gamma_0(N) and the integer basis of the lattice      *)
(* ------------------------------------------------------------------------- *)

let GAMMA0_FINITELY_GENERATED = prove
 (`!N. ~(N = 0)
       ==>
       finitely_generated_group(subgroup_generated modular_group
                                (congruence_subgroup_0 N)) /\
           ?s. FINITE s /\ s SUBSET congruence_subgroup_0 N /\
               group_carrier(subgroup_generated modular_group s) =
                   congruence_subgroup_0 N`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `finitely_generated_group modular_group` ASSUME_TAC THENL
   [REWRITE_TAC[FINITELY_GENERATED_GROUP] THEN
    EXISTS_TAC `{sl2_s,sl2_t}` THEN
    REWRITE_TAC[SUBGROUP_GENERATED_EQ; SL2Z_GENERATED; SL2Z_GROUP;
                FINITE_INSERT; FINITE_EMPTY; INSERT_SUBSET; EMPTY_SUBSET;
                MAT2_S_IN_SL2Z; MAT2_T_IN_SL2Z];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`modular_group`; `congruence_subgroup_0 N`]
    FINITELY_GENERATED_FINITE_INDEX_SUBGROUP) THEN
  ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0; SL2Z_GROUP] THEN
  ANTS_TAC THENL
   [MP_TAC(SPEC `N:num` FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_0) THEN
    ASM_REWRITE_TAC[group_cosets];
    ALL_TAC] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [FINITELY_GENERATED_GROUP] o
    check
    (fun th -> can (find_term ((=) `congruence_subgroup_0 N`)) (concl th)))
    THEN
  DISCH_THEN(X_CHOOSE_THEN `s:mat2->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `s:mat2->bool` THEN
  MP_TAC(MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP
    (SPEC `N:num` SUBGROUP_OF_CONGRUENCE_SUBGROUP_0)) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(s:mat2->bool) SUBSET congruence_subgroup_0 N` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `subgroup_generated modular_group s =
    subgroup_generated modular_group (congruence_subgroup_0 N)`
   (fun th -> ASM_REWRITE_TAC[th]) THEN
  ASM_MESON_TAC[SUBGROUP_GENERATED_IDEMPOT]);;

let GAMMA0_PERIOD_LATTICE_EQ_EPERIOD_SINGLE = prove
 (`!N x. x IN gamma0_period_lattice N
         ==> ?A. A IN congruence_subgroup_0 N /\
                 !f. cusp_form 2 (congruence_subgroup_0 N) f
                     ==> x f = eperiod f A`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `!f A. cusp_form 2 (congruence_subgroup_0 N) f /\
       A IN congruence_subgroup_0 N
          ==> f holomorphic_on upper_halfplane /\
              A IN group_carrier modular_group /\
              (!w. w IN upper_halfplane ==> modular_slash (&2) A f w = f w)`
  (LABEL_TAC "inv") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SMT_TAC[CUSP_FORM; GAMMA0_SUBSET_SL2Z; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix_1 integer_ring IN
      congruence_subgroup_0 N` (LABEL_TAC "id") THENL
   [MP_TAC(SPEC `N:num` SUBGROUP_OF_CONGRUENCE_SUBGROUP_0) THEN
    SIMP_TAC[subgroup_of; SL2Z_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y1 y2:(complex->complex)->complex.
      (?A. A IN congruence_subgroup_0 N /\
           !f. cusp_form 2 (congruence_subgroup_0 N) f ==> y1 f = eperiod f A)
               /\
      (?A. A IN congruence_subgroup_0 N /\
           !f. cusp_form 2 (congruence_subgroup_0 N) f ==> y2 f = eperiod f A)
      ==> ?A. A IN congruence_subgroup_0 N /\
              !f. cusp_form 2 (congruence_subgroup_0 N) f
                  ==> y1 f + y2 f = eperiod f A`
  (LABEL_TAC "add") THENL
   [REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `A1:mat2` STRIP_ASSUME_TAC)
     (X_CHOOSE_THEN `A2:mat2` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `ring_matrix_mul integer_ring (A1:mat2) (A2:mat2)` THEN
    ASM_SIMP_TAC[GAMMA0_MUL] THEN
    REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC EPERIOD_MUL THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:(complex->complex)->complex.
      (?A. A IN congruence_subgroup_0 N /\
           !f. cusp_form 2 (congruence_subgroup_0 N) f ==> y f = eperiod f A)
      ==> ?A. A IN congruence_subgroup_0 N /\
              !f. cusp_form 2 (congruence_subgroup_0 N) f
                  ==> --(y f) = eperiod f A`
  (LABEL_TAC "neg") THENL
   [GEN_TAC THEN DISCH_THEN(X_CHOOSE_THEN `A:mat2` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `mat2_adj A` THEN ASM_SIMP_TAC[GAMMA0_ADJ] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC EPERIOD_ADJ THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n A. A IN congruence_subgroup_0 N
          ==> ?B. B IN congruence_subgroup_0 N /\
                  !f. cusp_form 2 (congruence_subgroup_0 N) f
                      ==> Cx(&n) * eperiod f A = eperiod f B`
  (LABEL_TAC "nat") THENL
   [INDUCT_TAC THEN X_GEN_TAC `A:mat2` THEN DISCH_TAC THENL
     [EXISTS_TAC `(ring_matrix_1 integer_ring:mat2)` THEN
      ASM_REWRITE_TAC[EPERIOD_ID; COMPLEX_MUL_LZERO];
      REWRITE_TAC[GSYM REAL_OF_NUM_SUC; CX_ADD; COMPLEX_ADD_RDISTRIB;
                  COMPLEX_MUL_LID] THEN
      USE_THEN "add" (MP_TAC o SPECL
       [`\f:complex->complex. Cx(&n) * eperiod f A`;
        `\f:complex->complex. eperiod f A`]) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c A. A IN congruence_subgroup_0 N
          ==> ?B. B IN congruence_subgroup_0 N /\
                  !f. cusp_form 2 (congruence_subgroup_0 N) f
                      ==> Cx(real_of_int c) * eperiod f A = eperiod f B`
  (LABEL_TAC "int") THENL
   [REPEAT STRIP_TAC THEN DISJ_CASES_TAC(SPEC `c:int` INT_IMAGE) THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `n:num` SUBST1_TAC) THEN
    REWRITE_TAC[int_of_num_th; int_neg_th] THENL
     [ASM_SMT_TAC[];
      REWRITE_TAC[CX_NEG; COMPLEX_MUL_LNEG] THEN
      USE_THEN "neg" (MP_TAC o SPEC
       `\f:complex->complex. Cx(&n) * eperiod f A`) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c s. FINITE s
          ==> s SUBSET congruence_subgroup_0 N
              ==> ?B. B IN congruence_subgroup_0 N /\
                      !f. cusp_form 2 (congruence_subgroup_0 N) f
                          ==> vsum s (\A. Cx(real_of_int(c A)) *
                                          eperiod f A) = eperiod f B`
  (LABEL_TAC "vsum") THENL
   [GEN_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [DISCH_TAC THEN EXISTS_TAC `(ring_matrix_1 integer_ring:mat2)` THEN
      ASM_REWRITE_TAC[VSUM_CLAUSES; EPERIOD_ID; COMPLEX_VEC_0];
      MAP_EVERY X_GEN_TAC [`a:mat2`; `s:mat2->bool`] THEN STRIP_TAC THEN
      REWRITE_TAC[INSERT_SUBSET] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[VSUM_CLAUSES] THEN
      USE_THEN "add" (MP_TAC o SPECL
       [`\f:complex->complex. Cx(real_of_int(c(a:mat2))) * eperiod f a`;
        `\f:complex->complex.
           vsum s (\A. Cx(real_of_int(c A)) * eperiod f A)`]) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[gamma0_period_lattice; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:mat2->bool` (X_CHOOSE_THEN `c:mat2->int`
    STRIP_ASSUME_TAC)) THEN
  USE_THEN "vsum" (fun th -> MP_TAC(MP (MP
    (SPECL [`c:mat2->int`; `s:mat2->bool`] th)
    (ASSUME `FINITE(s:mat2->bool)`))
    (ASSUME `s SUBSET congruence_subgroup_0 N`))) THEN
  DISCH_THEN(X_CHOOSE_THEN `B:mat2` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `B:mat2` THEN ASM_SIMP_TAC[]);;

let FINITELY_GENERATED_GROUP_IMP_INTEGER_MODULE = prove
 (`!(G:B group) e.
        module integer_ring (G,e) /\ finitely_generated_group G
        ==> finitely_generated_module integer_ring (G,e)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[finitely_generated_group] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `s:B->bool`
    STRIP_ASSUME_TAC)) THEN
  REWRITE_TAC[finitely_generated_module] THEN
  EXISTS_TAC `group_carrier G INTER (s:B->bool)` THEN
  ASM_SIMP_TAC[FINITE_INTER; INTER_SUBSET] THEN
  MP_TAC(ISPECL [`integer_ring`; `(G:B group,e:int->B->B)`;
                 `group_carrier G INTER (s:B->bool)`] SUBMODULE_MODULE_SPAN)
                     THEN
  ASM_REWRITE_TAC[submodule] THEN STRIP_TAC THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [ASM_SMT_TAC[subgroup_of]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
  ONCE_REWRITE_TAC[SUBGROUP_GENERATED_RESTRICT] THEN
  MATCH_MP_TAC SUBGROUP_GENERATED_MINIMAL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MODULE_SPAN_SUPERSET THEN REWRITE_TAC[INTER_SUBSET]);;

let GAMMA0_PERIOD_LATTICE_INTEGER_BASIS =
  let lzpow = prove
 (`!N x a. group_zpow (gamma0_period_lattice_group N) x a =
           (\f. Cx(real_of_int a) * x f)`,
  SUBGOAL_THEN
   `!N x n. group_pow (gamma0_period_lattice_group N) x n =
            (\f. Cx(&n) * x f)`
  ASSUME_TAC THENL
   [GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
    ASM_REWRITE_TAC[group_pow; GAMMA0_PERIOD_LATTICE_GROUP; FUN_EQ_THM] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_SUC; CX_ADD] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[group_zpow] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[GAMMA0_PERIOD_LATTICE_GROUP; FUN_EQ_THM] THENL
   [X_GEN_TAC `f:complex->complex` THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    AP_TERM_TAC THEN
    ASM_SIMP_TAC[GSYM int_of_num_th; INT_OF_NUM_OF_INT];
    X_GEN_TAC `f:complex->complex` THEN
    SUBGOAL_THEN `&(num_of_int(--a)) = real_of_int(--a)` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM int_of_num_th] THEN AP_TERM_TAC THEN
      MATCH_MP_TAC INT_OF_NUM_OF_INT THEN ASM_INT_ARITH_TAC;
      REWRITE_TAC[int_neg_th; CX_NEG] THEN CONV_TAC COMPLEX_RING]]) in
  let lsum = prove
 (`!N (g:K->(complex->complex)->complex) t.
        FINITE t /\
        (!i. i IN t ==> g i IN group_carrier(gamma0_period_lattice_group N))
        ==> group_sum (gamma0_period_lattice_group N) t g =
            (\f. vsum t (\i. g i f))`,
  GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ] THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GROUP_SUM_CLAUSES_EXISTS; VSUM_CLAUSES; COMPLEX_VEC_0;
                GAMMA0_PERIOD_LATTICE_GROUP];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:K`; `t:K->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`gamma0_period_lattice_group N`; `a:K`; `t:K->bool`;
                 `g:K->(complex->complex)->complex`]
    ABELIAN_GROUP_SUM_CLAUSES) THEN
  ASM_SIMP_TAC[GAMMA0_PERIOD_LATTICE_GROUP; FINITE_RESTRICT] THEN
  DISCH_THEN(K ALL_TAC) THEN
  ASM_SIMP_TAC[VSUM_CLAUSES]) in
  let lfg = prove
 (`!N. ~(N = 0)
       ==> finitely_generated_group (gamma0_period_lattice_group N)`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`subgroup_generated modular_group (congruence_subgroup_0 N)`;
    `gamma0_period_lattice_group N`;
    `\A:mat2 f:complex->complex.
       if cusp_form 2 (congruence_subgroup_0 N) f then eperiod f A else
           Cx(&0)`]
   FINITELY_GENERATED_GROUP_EPIMORPHIC_IMAGE) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[GAMMA0_FINITELY_GENERATED] THEN
  REWRITE_TAC[group_epimorphism; GROUP_HOMOMORPHISM] THEN
  SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
           SUBGROUP_OF_CONGRUENCE_SUBGROUP_0] THEN
  REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 SUBGROUP_GENERATED));
              SL2Z_GROUP; GAMMA0_PERIOD_LATTICE_GROUP] THEN
  SUBGOAL_THEN
   `!A. A IN congruence_subgroup_0 N
        ==> (\f:complex->complex.
               if cusp_form 2 (congruence_subgroup_0 N) f then eperiod f A else
                   Cx(&0)) IN
            {x | x IN gamma0_period_lattice N /\
                 !f. ~cusp_form 2 (congruence_subgroup_0 N) f
                     ==> x f = Cx(&0)}`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
    SIMP_TAC[] THEN MATCH_MP_TAC GAMMA0_PERIOD_LATTICE_EQ THEN
    EXISTS_TAC `\f:complex->complex. eperiod f A` THEN
    ASM_SIMP_TAC[GAMMA0_PERIOD_LATTICE_EPERIOD];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE];
    MAP_EVERY X_GEN_TAC [`A:mat2`; `B:mat2`] THEN STRIP_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `f:complex->complex` THEN
    COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_ADD_LID] THEN
    MATCH_MP_TAC EPERIOD_MUL THEN
    ASM_SMT_TAC[CUSP_FORM; GAMMA0_SUBSET_SL2Z; SUBSET];
    MATCH_MP_TAC SUBSET_ANTISYM THEN ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `x:(complex->complex)->complex` THEN
    REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`N:num`; `x:(complex->complex)->complex`]
      GAMMA0_PERIOD_LATTICE_EQ_EPERIOD_SINGLE) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `A:mat2` THEN STRIP_TAC THEN ASM_REWRITE_TAC[FUN_EQ_THM] THEN
    X_GEN_TAC `f:complex->complex` THEN COND_CASES_TAC THEN ASM_SIMP_TAC[]]) in
  let ltors = prove
 (`!N. module_torsion integer_ring
        (gamma0_period_lattice_group N,
         (\n x. group_zpow (gamma0_period_lattice_group N) x n)) =
       {group_id (gamma0_period_lattice_group N)}`,
  GEN_TAC THEN
  REWRITE_TAC[module_torsion; INTEGER_RING; IN_UNIV; lzpow;
              GAMMA0_PERIOD_LATTICE_GROUP; EXTENSION; IN_ELIM_THM;
              IN_SING] THEN
  X_GEN_TAC `x:(complex->complex)->complex` THEN EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
      (X_CHOOSE_THEN `a:int` STRIP_ASSUME_TAC)) THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `f:complex->complex` THEN
    FIRST_X_ASSUM(MP_TAC o C AP_THM `f:complex->complex`) THEN
    REWRITE_TAC[COMPLEX_ENTIRE; CX_INJ] THEN
    ASM_REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[GAMMA0_PERIOD_LATTICE_0] THEN
    EXISTS_TAC `&1:int` THEN REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
    CONV_TAC INT_REDUCE_CONV]) in
  let lspan = prove
 (`!N b x.
     FINITE b /\ b SUBSET group_carrier(gamma0_period_lattice_group N) /\
     x IN module_span integer_ring
           (gamma0_period_lattice_group N,
            (\n x. group_zpow (gamma0_period_lattice_group N) x n)) b
     ==> ?c. x = (\f. vsum b (\y. Cx(real_of_int(c y)) * y f))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`integer_ring`; `gamma0_period_lattice_group N`;
    `\n x. group_zpow (gamma0_period_lattice_group N) x n`;
    `b:((complex->complex)->complex)->bool`;
    `{x:(complex->complex)->complex |
        ?c. x = (\f. vsum b (\y. Cx(real_of_int(c y)) * y f))}`]
   MODULE_SPAN_MINIMAL) THEN
  ANTS_TAC THENL [ALL_TAC; ASM SET_TAC[]] THEN
  UNDISCH_TAC `b SUBSET group_carrier(gamma0_period_lattice_group N)` THEN
  REWRITE_TAC[submodule; subgroup_of; INTEGER_RING; IN_UNIV; lzpow;
              GAMMA0_PERIOD_LATTICE_GROUP; IN_ELIM_THM; SUBSET; IN_INTER] THEN
  DISCH_TAC THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `z:(complex->complex)->complex` THEN
    DISCH_THEN(X_CHOOSE_THEN `c:((complex->complex)->complex)->int`
      SUBST1_TAC) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GAMMA0_PERIOD_LATTICE_VSUM THEN ASM_REWRITE_TAC[] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC GAMMA0_PERIOD_LATTICE_INT_MUL THEN
      ASM_SIMP_TAC[];
      REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
      MATCH_MP_TAC VSUM_EQ_0 THEN
      ASM_SIMP_TAC[COMPLEX_VEC_0; COMPLEX_MUL_RZERO]];
    EXISTS_TAC `\y:(complex->complex)->complex. &0:int` THEN
    REWRITE_TAC[int_of_num_th; COMPLEX_MUL_LZERO] THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0];
    X_GEN_TAC `z:(complex->complex)->complex` THEN
    DISCH_THEN(X_CHOOSE_THEN `c:((complex->complex)->complex)->int`
      SUBST1_TAC) THEN
    EXISTS_TAC `\y:(complex->complex)->complex. --(c y):int` THEN
    ASM_SIMP_TAC[FUN_EQ_THM; int_neg_th; CX_NEG; COMPLEX_MUL_LNEG;
                 VSUM_NEG];
    MAP_EVERY X_GEN_TAC [`z:(complex->complex)->complex`;
                         `w:(complex->complex)->complex`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `c:((complex->complex)->complex)->int` SUBST1_TAC)
     (X_CHOOSE_THEN `d:((complex->complex)->complex)->int` SUBST1_TAC)) THEN
    EXISTS_TAC `\y:(complex->complex)->complex. c y + d y:int` THEN
    ASM_SIMP_TAC[FUN_EQ_THM; int_add_th; CX_ADD; COMPLEX_ADD_RDISTRIB;
                 VSUM_ADD];
    MAP_EVERY X_GEN_TAC [`a:int`; `z:(complex->complex)->complex`] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:((complex->complex)->complex)->int`
      SUBST1_TAC) THEN
    EXISTS_TAC `\y:(complex->complex)->complex. a * c y:int` THEN
    ASM_SIMP_TAC[FUN_EQ_THM; int_mul_th; CX_MUL; GSYM COMPLEX_MUL_ASSOC;
                 VSUM_COMPLEX_LMUL];
    X_GEN_TAC `y0:(complex->complex)->complex` THEN STRIP_TAC THEN
    EXISTS_TAC `\y:(complex->complex)->complex.
                  if y = y0 then &1:int else &0` THEN
    ONCE_REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `f:complex->complex` THEN
    BETA_TAC THEN
    SUBGOAL_THEN
     `(\y:(complex->complex)->complex.
         Cx(real_of_int(if y = y0 then &1 else &0)) * y f) =
      (\y. if y = y0 then y0 f else vec 0)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[int_of_num_th; COMPLEX_MUL_LID; COMPLEX_MUL_LZERO;
                      COMPLEX_VEC_0];
      ASM_REWRITE_TAC[VSUM_DELTA]]]) in
  prove
 (`!N. ~(N = 0)
       ==> ?B. FINITE B /\ B SUBSET gamma0_period_lattice N /\
               (!b f. b IN B /\ ~cusp_form 2 (congruence_subgroup_0 N) f
                ==> b f = Cx(&0)) /\
               (!x. x IN gamma0_period_lattice N
                    ==> ?c. !f. cusp_form 2 (congruence_subgroup_0 N) f
                                ==> x f = vsum B (\b. Cx(real_of_int(c b)) *
                                                      b f)) /\
               (!c. (!f. cusp_form 2 (congruence_subgroup_0 N) f
                         ==> vsum B (\b. Cx(real_of_int(c b)) * b f) =
                             Cx(&0))
                    ==> !b. b IN B ==> c b = &0)`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `module integer_ring
     (gamma0_period_lattice_group N,
      (\n x. group_zpow (gamma0_period_lattice_group N) x n))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_INTEGER_RING_ZPOW THEN
    REWRITE_TAC[GAMMA0_PERIOD_LATTICE_GROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_ring`; `gamma0_period_lattice_group N`;
                 `\n x. group_zpow (gamma0_period_lattice_group N) x n`]
    PID_TORSION_FREE_FREE) THEN
  ASM_SIMP_TAC[PID_INTEGER_RING; ltors; lfg;
                FINITELY_GENERATED_GROUP_IMP_INTEGER_MODULE] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:((complex->complex)->complex)->bool`
    STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `B:((complex->complex)->complex)->bool` THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [module_basis]) THEN
  REWRITE_TAC[module_independent] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!b f. b IN B /\ ~cusp_form 2 (congruence_subgroup_0 N) f ==> b f = Cx(&0)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `B SUBSET group_carrier(gamma0_period_lattice_group N)` THEN
    REWRITE_TAC[SUBSET; GAMMA0_PERIOD_LATTICE_GROUP; IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[SUBSET; GAMMA0_PERIOD_LATTICE_CARRIER];
    X_GEN_TAC `x:(complex->complex)->complex` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`N:num`; `x:(complex->complex)->complex`]
      GAMMA0_PERIOD_LATTICE_RESTRICT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`N:num`; `B:((complex->complex)->complex)->bool`;
                  `\f. if cusp_form 2 (congruence_subgroup_0 N) f then
                       (x:(complex->complex)->complex) f else Cx(&0)`]
      lspan) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `c:((complex->complex)->complex)->int` THEN
    DISCH_THEN(fun th -> X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN
      MP_TAC(AP_THM th `f:complex->complex`)) THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `c:((complex->complex)->complex)->int` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`B:((complex->complex)->complex)->bool`;
      `c:((complex->complex)->complex)->int`] o
     check (is_forall o concl)) THEN
    ASM_REWRITE_TAC[INTEGER_RING; IN_UNIV; SUBSET_REFL] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPECL [`N:num`;
      `\x. group_zpow (gamma0_period_lattice_group N) x
             ((c:((complex->complex)->complex)->int) x)`;
      `B:((complex->complex)->complex)->bool`] lsum) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[GROUP_ZPOW; SUBSET]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[lzpow; GAMMA0_PERIOD_LATTICE_GROUP; FUN_EQ_THM] THEN
    X_GEN_TAC `f:complex->complex` THEN
    ASM_CASES_TAC `cusp_form 2 (congruence_subgroup_0 N) f` THEN
    ASM_SIMP_TAC[] THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
    ASM_SIMP_TAC[COMPLEX_VEC_0; COMPLEX_MUL_RZERO]]);;

(* ------------------------------------------------------------------------- *)
(* Real and imaginary parts of the periods of a basis                        *)
(* ------------------------------------------------------------------------- *)

let MODULAR_RE_IM_EPERIOD_INDEPENDENT = prove
 (`!N E (d:(complex->complex)#bool->real).
        ~(N = 0) /\ findep E /\
            (!f. f IN E ==> cusp_form 2 (congruence_subgroup_0 N) f) /\
        (!A. A IN congruence_subgroup_0 N
             ==> sum (E CROSS (:bool))
                   (\p. d p * (if SND p then Re(eperiod (FST p) A)
                               else Im(eperiod (FST p) A))) = &0)
        ==> !p. p IN E CROSS (:bool) ==> d p = &0`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "hyp")))) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [findep]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ind")) THEN
  SUBGOAL_THEN
   `!c s. FINITE s
          ==> s SUBSET E
              ==> cusp_form 2 (congruence_subgroup_0 N)
                    (\z. vsum s (\f:complex->complex. c f * f z))`
  (LABEL_TAC "cf") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`2`; `congruence_subgroup_0 N`; `\f:complex->complex. f`;
                   `c:(complex->complex)->complex`;
                   `s:(complex->complex)->bool`] CUSP_FORM_VSUM) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SMT_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c s. FINITE s
          ==> s SUBSET E
              ==> !A. A IN congruence_subgroup_0 N
                      ==> eperiod (\z. vsum s (\f:complex->complex.
                                                  c f * f z)) A =
                          vsum s (\f. c f * eperiod f A)`
  (LABEL_TAC "lin") THENL
   [GEN_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [REWRITE_TAC[VSUM_CLAUSES; COMPLEX_VEC_0] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC EPERIOD_ZERO THEN
      ASM_SMT_TAC[GAMMA0_SUBSET_SL2Z; SUBSET];
      MAP_EVERY X_GEN_TAC [`a:complex->complex`;
                           `s:(complex->complex)->bool`] THEN
      REWRITE_TAC[INSERT_SUBSET] THEN REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[VSUM_CLAUSES] THEN
      USE_THEN "cf" (fun th -> MP_TAC(MP (MP (SPECL
        [`c:(complex->complex)->complex`; `s:(complex->complex)->bool`] th)
        (ASSUME `FINITE(s:(complex->complex)->bool)`))
        (ASSUME `s SUBSET (E:(complex->complex)->bool)`))) THEN
      DISCH_TAC THEN
      MP_TAC(ISPECL [`a:complex->complex`;
                     `\z. vsum s (\f:complex->complex. c f * f z)`;
                     `(c:(complex->complex)->complex) a`; `Cx(&1)`;
                     `A:mat2`] EPERIOD_LINEAR) THEN
      REWRITE_TAC[COMPLEX_MUL_LID] THEN ANTS_TAC THENL
       [ASM_SMT_TAC[CUSP_FORM; GAMMA0_SUBSET_SL2Z; SUBSET];
        DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  ABBREV_TAC
   `c0 = \f:complex->complex.
           Cx((d:(complex->complex)#bool->real)(f,T)) - ii * Cx(d(f,F))` THEN
  SUBGOAL_THEN
   `!f:complex->complex. f IN E ==> (c0:(complex->complex)->complex) f = Cx(&0)`
  ASSUME_TAC THENL
   [USE_THEN "ind" (MP_TAC o SPEC
     `c0:(complex->complex)->complex`) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPECL [`N:num`;
      `\z. vsum E (\f:complex->complex.
                     (c0:(complex->complex)->complex) f * f z)`]
      MODULAR_EQ_ZERO_OF_FORALL_RE_PERIOD_EQ_ZERO) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "cf" (fun th -> MP_TAC(MP (MP (SPECL
      [`c0:(complex->complex)->complex`;
       `E:(complex->complex)->bool`] th)
      (ASSUME `FINITE(E:(complex->complex)->bool)`))
      (ISPEC `E:(complex->complex)->bool` SUBSET_REFL))) THEN
    REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `A:mat2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`\z. vsum E (\f:complex->complex.
                     (c0:(complex->complex)->complex) f * f z)`;
      `A:mat2`] EPERIOD_EQ_PATH_INTEGRAL_LINEPATH) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[CUSP_FORM; GAMMA0_SUBSET_SL2Z; SUBSET];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    USE_THEN "lin" (fun th -> MP_TAC(SPEC `A:mat2` (MP (MP (SPECL
      [`c0:(complex->complex)->complex`;
       `E:(complex->complex)->bool`] th)
      (ASSUME `FINITE(E:(complex->complex)->bool)`))
      (ISPEC `E:(complex->complex)->bool` SUBSET_REFL)))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RE_VSUM] THEN EXPAND_TAC "c0" THEN
    REWRITE_TAC[COMPLEX_SUB_RDISTRIB; RE_SUB; GSYM COMPLEX_MUL_ASSOC;
                RE_MUL_CX; RE_MUL_II; IM_MUL_CX] THEN
    USE_THEN "hyp" (MP_TAC o SPEC `A:mat2`) THEN
    REWRITE_TAC[ASSUME `(A:mat2) IN congruence_subgroup_0 N`] THEN
    SIMP_TAC[SUM_CROSS_UNIV_BOOL;
              ASSUME `FINITE(E:(complex->complex)->bool)`] THEN
    MATCH_MP_TAC(REAL_ARITH `x:real = y ==> x = &0 ==> y = &0`) THEN
    MATCH_MP_TAC SUM_EQ THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_UNIV] THEN
  MAP_EVERY X_GEN_TAC [`f:complex->complex`; `t:bool`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `f:complex->complex`) THEN
  EXPAND_TAC "c0" THEN
  ASM_REWRITE_TAC[COMPLEX_EQ; RE_SUB; IM_SUB; RE_CX; IM_CX; RE_MUL_II;
                  IM_MUL_II] THEN
  BOOL_CASES_TAC `t:bool` THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Linear functionals on spaces of cusp forms                                *)
(* ------------------------------------------------------------------------- *)

let FBASIS_LINEAR_FUNCTIONAL_EQ_ZERO = prove
 (`!S E (lam:(complex->complex)->complex).
        fspace S /\ fbasis S E /\
        (!f g. f IN S /\ g IN S ==> lam(\z. f z + g z) = lam f + lam g) /\
        (!f a. f IN S ==> lam(\z. a * f z) = a * lam f) /\
        (!f g. f IN S /\ g IN S /\ (!z. z IN upper_halfplane ==> f z = g z)
               ==> lam f = lam g) /\
        (!e. e IN E ==> lam e = Cx(&0))
        ==> !f. f IN S ==> lam f = Cx(&0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[fbasis; findep] THEN
  INTRO_TAC "fs (sub (fin ind) sp) add hom resp zero" THEN
  SUBGOAL_THEN
   `!(c:(complex->complex)->complex) K.
        FINITE K /\ K SUBSET S
        ==> (\z. vsum K (\b. c b * b z)) IN S`
  (LABEL_TAC "mem") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`c:(complex->complex)->complex`; `\b:complex->complex. b`]
      (MP (ISPEC `K:(complex->complex)->bool`
        (MP (ISPEC `S:(complex->complex)->bool` FSPACE_VSUM_MEM)
            (ASSUME `fspace (S:(complex->complex)->bool)`)))
        (ASSUME `FINITE (K:(complex->complex)->bool)`))) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL [ASM SET_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `lam (\z:complex. Cx(&0)) = Cx(&0)` (LABEL_TAC "z0") THENL
   [USE_THEN "hom" (MP_TAC o BETA_RULE o
      ISPECL [`\z:complex. Cx(&0)`; `Cx(&0)`]) THEN
    REWRITE_TAC[COMPLEX_MUL_LZERO] THEN ANTS_TAC THENL
     [USE_THEN "fs" (ACCEPT_TAC o CONJUNCT1 o REWRITE_RULE[fspace]);
      SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(c:(complex->complex)->complex) K.
        FINITE K ==> K SUBSET E
        ==> lam (\z. vsum K (\b. c b * b z)) = Cx(&0)`
  (LABEL_TAC "sum0") THENL
   [GEN_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[VSUM_CLAUSES; COMPLEX_VEC_0]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC
     [`x:complex->complex`; `K:(complex->complex)->bool`] THEN
    REWRITE_TAC[INSERT_SUBSET] THEN STRIP_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[VSUM_CLAUSES] THEN
    SUBGOAL_THEN `(x:complex->complex) IN S /\ K SUBSET S` STRIP_ASSUME_TAC
    THENL [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(\z. c (x:complex->complex) * x z) IN S` ASSUME_TAC THENL
     [USE_THEN "fs" (MP_TAC o ISPECL
       [`x:complex->complex`; `x:complex->complex`;
        `c (x:complex->complex):complex`; `Cx(&0)`] o CONJUNCT1 o CONJUNCT2 o
        REWRITE_RULE[fspace]) THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_RID];
      ALL_TAC] THEN
    USE_THEN "add" (MP_TAC o ISPECL [`\z. c (x:complex->complex) * x z`;
        `\z. vsum K (\b:complex->complex. c b * b z)`]) THEN
    ASM_SIMP_TAC[COMPLEX_MUL_RZERO; COMPLEX_ADD_LID];
    ALL_TAC] THEN
  X_GEN_TAC `h:complex->complex` THEN DISCH_TAC THEN
  USE_THEN "sp" (X_CHOOSE_TAC `c:(complex->complex)->complex` o
    C MP (ASSUME `(h:complex->complex) IN S`) o SPEC `h:complex->complex`) THEN
  TRANS_TAC EQ_TRANS
   `lam (\z. vsum E (\b:complex->complex. c b * b z)):complex` THEN
  CONJ_TAC THENL
   [USE_THEN "resp" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    USE_THEN "sum0" (MATCH_MP_TAC o REWRITE_RULE[IMP_IMP]) THEN
    ASM_REWRITE_TAC[SUBSET_REFL]]);;

let GAMMA0_PERIOD_LATTICE_LINEAR_UHP = prove
 (`!N x. x IN gamma0_period_lattice N
         ==>
         (!f g. cusp_form 2 (congruence_subgroup_0 N) f /\
          cusp_form 2 (congruence_subgroup_0 N) g
                    ==> x(\z. f z + g z) = x f + x g) /\
             (!f a. cusp_form 2 (congruence_subgroup_0 N) f
              ==> x(\z. a * f z) = a * x f) /\
             (!f g. cusp_form 2 (congruence_subgroup_0 N) f /\
              cusp_form 2 (congruence_subgroup_0 N) g /\
                    (!z. z IN upper_halfplane ==> f z = g z)
                    ==> x f = x g)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[gamma0_period_lattice; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:mat2->bool`
   (X_CHOOSE_THEN `c:mat2->int` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `!f g a b. cusp_form 2 (congruence_subgroup_0 N) f /\
       cusp_form 2 (congruence_subgroup_0 N) g
              ==> cusp_form 2 (congruence_subgroup_0 N)
                  (\z. a * f z + b * g z)`
  (LABEL_TAC "cl") THENL
   [MP_TAC(SPECL [`N:num`; `2`] FSPACE_CUSP_GAMMA0) THEN
    REWRITE_TAC[fspace; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f g a b A. cusp_form 2 (congruence_subgroup_0 N) f /\
       cusp_form 2 (congruence_subgroup_0 N) g /\
                A IN s
                ==> eperiod (\z. a * f z + b * g z) A =
                    a * eperiod f A + b * eperiod g A`
  (LABEL_TAC "lin") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC EPERIOD_LINEAR THEN
    ASM_SMT_TAC[CUSP_FORM; GAMMA0_SUBSET_SL2Z; SUBSET];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`f:complex->complex`; `g:complex->complex`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `cusp_form 2 (congruence_subgroup_0 N) (\z. f z + g z)`
    ASSUME_TAC THENL
     [USE_THEN "cl" (MP_TAC o SPECL [`f:complex->complex`;
        `g:complex->complex`; `Cx(&1)`; `Cx(&1)`]) THEN
      REWRITE_TAC[COMPLEX_MUL_LID] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM VSUM_ADD] THEN MATCH_MP_TAC VSUM_EQ THEN
    X_GEN_TAC `A:mat2` THEN DISCH_TAC THEN BETA_TAC THEN
    REWRITE_TAC[GSYM COMPLEX_ADD_LDISTRIB] THEN AP_TERM_TAC THEN
    USE_THEN "lin" (MP_TAC o SPECL [`f:complex->complex`;
      `g:complex->complex`; `Cx(&1)`; `Cx(&1)`; `A:mat2`]) THEN
    REWRITE_TAC[COMPLEX_MUL_LID] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`f:complex->complex`; `a:complex`] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `cusp_form 2 (congruence_subgroup_0 N) (\z. a * f z)`
    ASSUME_TAC THENL
     [USE_THEN "cl" (MP_TAC o SPECL [`f:complex->complex`;
        `f:complex->complex`; `a:complex`; `Cx(&0)`]) THEN
      REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_RID] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL] THEN MATCH_MP_TAC VSUM_EQ THEN
    X_GEN_TAC `A:mat2` THEN DISCH_TAC THEN BETA_TAC THEN
    USE_THEN "lin" (MP_TAC o SPECL [`f:complex->complex`;
      `f:complex->complex`; `a:complex`; `Cx(&0)`; `A:mat2`]) THEN
    REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_RID] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN CONV_TAC COMPLEX_RING;
    MAP_EVERY X_GEN_TAC [`f:complex->complex`; `g:complex->complex`] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[] THEN MATCH_MP_TAC VSUM_EQ THEN
    X_GEN_TAC `A:mat2` THEN DISCH_TAC THEN BETA_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC EPERIOD_UHP_EQ THEN
    ASM_SMT_TAC[CUSP_FORM; GAMMA0_SUBSET_SL2Z; SUBSET]]);;

(* ========================================================================= *)
(* NARROW: the span condition is stated for C-linear maps phi that respect   *)
(* equality on the upper half plane (HOL cusp forms are functions on all of  *)
(* C); Z-independence of B is the integer case of the R-independence.        *)
(* ========================================================================= *)

let MODULAR_EXISTS_BASIS_PERIOD_LATTICE_LINEAR_INDEPENDENT_REAL_SPAN_EQ_TOP =
  let coords = prove
 (`!N (B:((complex->complex)->complex)->bool).
        ~(N = 0) /\ FINITE B /\ B SUBSET gamma0_period_lattice N /\
        (!x. x IN gamma0_period_lattice N
             ==> ?c. !f. cusp_form 2 (congruence_subgroup_0 N) f
                         ==> x f = vsum B (\b. Cx(real_of_int(c b)) * b f)) /\
        (!c. (!f. cusp_form 2 (congruence_subgroup_0 N) f
                  ==> vsum B (\b. Cx(real_of_int(c b)) * b f) = Cx(&0))
             ==> !b. b IN B ==> c b = &0)
        ==> ?psi:((complex->complex)->complex)->mat2->real.
              (!A f. A IN congruence_subgroup_0 N /\
               cusp_form 2 (congruence_subgroup_0 N) f
                     ==> eperiod f A = vsum B (\b. Cx(psi b A) * b f)) /\
              (!b. b IN B
                   ==> sl2z_parabolic_hom (congruence_subgroup_0 N)
                       (\A. Cx(psi b A))) /\
              (!b'. b' IN B
                    ==> ?A. A IN congruence_subgroup_0 N /\
                            !b. b IN B
                                ==> psi b A = if b = b' then &1 else &0)`,
  REPEAT GEN_TAC THEN INTRO_TAC "nz fin sub span ind" THEN
  SUBGOAL_THEN
   `!c1 c2:((complex->complex)->complex)->int.
        (!f. cusp_form 2 (congruence_subgroup_0 N) f
             ==> vsum B (\b. Cx(real_of_int(c1 b)) * b f) =
                 vsum B (\b. Cx(real_of_int(c2 b)) * b f))
        ==> !b. b IN B ==> c1 b = c2 b`
  (LABEL_TAC "uniq") THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "ind" (MP_TAC o BETA_RULE o
      SPEC `\b. (c1:((complex->complex)->complex)->int) b - c2 b`) THEN
    REWRITE_TAC[INT_SUB_0] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN
    REWRITE_TAC[int_sub_th; CX_SUB; COMPLEX_SUB_RDISTRIB] THEN
    ASM_SIMP_TAC[VSUM_SUB; COMPLEX_SUB_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?C:mat2->((complex->complex)->complex)->int.
      !A. A IN congruence_subgroup_0 N
          ==> !f. cusp_form 2 (congruence_subgroup_0 N) f
                  ==> eperiod f A = vsum B (\b. Cx(real_of_int(C A b)) * b f)`
  (X_CHOOSE_THEN `C:mat2->((complex->complex)->complex)->int`
    (LABEL_TAC "co")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `A:mat2` THEN DISCH_TAC THEN
    USE_THEN "span" (MP_TAC o SPEC `\f:complex->complex. eperiod f A`) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[gamma0_period_lattice; IN_ELIM_THM] THEN
      MAP_EVERY EXISTS_TAC [`{A:mat2}`; `\D:mat2. &1:int`] THEN
      ASM_SIMP_TAC[FINITE_SING; SING_SUBSET; VSUM_SING; int_of_num_th;
                   COMPLEX_MUL_LID];
      SIMP_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC `\b A. real_of_int((C:mat2->((complex->complex)->complex)->int)
                                A b)` THEN
  BETA_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[];
    X_GEN_TAC `b:(complex->complex)->complex` THEN DISCH_TAC THEN
    REWRITE_TAC[sl2z_parabolic_hom] THEN CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`P:mat2`; `Q:mat2`] THEN STRIP_TAC THEN
      REWRITE_TAC[GSYM CX_ADD; CX_INJ; GSYM int_add_th] THEN AP_TERM_TAC THEN
      USE_THEN "uniq" (MP_TAC o BETA_RULE o SPECL
       [`(C:mat2->((complex->complex)->complex)->int)
        (ring_matrix_mul integer_ring (P:mat2) Q)`;
        `\b. (C:mat2->((complex->complex)->complex)->int) P b + C Q b`]) THEN
      ANTS_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
      X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN
      REWRITE_TAC[int_add_th; CX_ADD; COMPLEX_ADD_RDISTRIB] THEN
      ASM_SIMP_TAC[VSUM_ADD] THEN
      SUBGOAL_THEN `eperiod f (ring_matrix_mul integer_ring P Q) =
          eperiod f P + eperiod f Q`
      MP_TAC THENL
       [MP_TAC(SPECL [`N:num`; `f:complex->complex`] EPERIOD_PARABOLIC_HOM) THEN
        ASM_REWRITE_TAC[sl2z_parabolic_hom] THEN ASM_SMT_TAC[];
        ASM_SIMP_TAC[GAMMA0_MUL]];
      X_GEN_TAC `P:mat2` THEN STRIP_TAC THEN
      SUBGOAL_THEN `(C:mat2->((complex->complex)->complex)->int) P b = &0`
       (fun th -> REWRITE_TAC[th; int_of_num_th]) THEN
      USE_THEN "ind" (MP_TAC o
        SPEC `(C:mat2->((complex->complex)->complex)->int) P`) THEN
      ANTS_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
      X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN
      MP_TAC(SPECL [`N:num`; `f:complex->complex`; `P:mat2`]
        EPERIOD_PARABOLIC_ZERO) THEN
      ASM_SIMP_TAC[]];
    X_GEN_TAC `b':(complex->complex)->complex` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`N:num`; `b':(complex->complex)->complex`]
      GAMMA0_PERIOD_LATTICE_EQ_EPERIOD_SINGLE) THEN
    ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `P:mat2` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `P:mat2` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `!b. b IN B
          ==> (C:mat2->((complex->complex)->complex)->int) P b =
              (\b. if b = b' then &1 else &0) b`
    MP_TAC THENL
     [USE_THEN "uniq" MATCH_MP_TAC THEN
      X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN
      TRANS_TAC EQ_TRANS `(b':(complex->complex)->complex) f` THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      TRANS_TAC EQ_TRANS
       `vsum B (\b. if b = b' then (b':(complex->complex)->complex) f
                    else vec 0)` THEN
      CONJ_TAC THENL
       [ASM_REWRITE_TAC[VSUM_DELTA];
        MATCH_MP_TAC VSUM_EQ THEN
        X_GEN_TAC `b:(complex->complex)->complex` THEN DISCH_TAC THEN
        BETA_TAC THEN COND_CASES_TAC THEN
        ASM_REWRITE_TAC[int_of_num_th; COMPLEX_MUL_LID; COMPLEX_MUL_LZERO;
                        COMPLEX_VEC_0]];
      DISCH_TAC THEN X_GEN_TAC `b:(complex->complex)->complex` THEN
      DISCH_TAC THEN ASM_SIMP_TAC[] THEN COND_CASES_TAC THEN
      REWRITE_TAC[int_of_num_th]]]) in
  let card_le = prove
 (`!N (B:((complex->complex)->complex)->bool)
    (psi:((complex->complex)->complex)->mat2->real).
        ~(N = 0) /\ FINITE B /\
        (!b. b IN B
         ==> sl2z_parabolic_hom (congruence_subgroup_0 N) (\A. Cx(psi b A))) /\
        (!b'. b' IN B
              ==> ?A. A IN congruence_subgroup_0 N /\
                      !b. b IN B ==> psi b A = if b = b' then &1 else &0)
        ==> CARD B <= 2 * fdim {f | cusp_form 2 (congruence_subgroup_0 N) f}`,
  REPEAT GEN_TAC THEN INTRO_TAC "nz fin par delta" THEN
  MATCH_MP_TAC(BETA_RULE(ISPECL
   [`N:num`; `B:((complex->complex)->complex)->bool`;
    `\b A. Cx((psi:((complex->complex)->complex)->mat2->real) b A)`]
   GAMMA0_PARABOLIC_HOMS_LE_TWO_DIM_S2)) THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `c:((complex->complex)->complex)->complex` THEN
  DISCH_THEN(LABEL_TAC "cz") THEN
  X_GEN_TAC `b':(complex->complex)->complex` THEN DISCH_TAC THEN
  USE_THEN "delta" (X_CHOOSE_THEN `P:mat2` STRIP_ASSUME_TAC o
    C MP (ASSUME `(b':(complex->complex)->complex) IN B`) o
    SPEC `b':(complex->complex)->complex`) THEN
  USE_THEN "cz" (MP_TAC o C MP (ASSUME `(P:mat2) IN congruence_subgroup_0 N`) o
    SPEC `P:mat2`) THEN
  SUBGOAL_THEN
   `vsum B (\j. c j * Cx(psi j (P:mat2))) =
    vsum B (\j. if j = b' then c (b':(complex->complex)->complex)
                else vec 0)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN
    X_GEN_TAC `j:(complex->complex)->complex` THEN DISCH_TAC THEN
    BETA_TAC THEN ASM_SIMP_TAC[] THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_RID; COMPLEX_MUL_RZERO; COMPLEX_VEC_0];
    ASM_REWRITE_TAC[VSUM_DELTA]]) in
  let card_ge = prove
 (`!N (B:((complex->complex)->complex)->bool)
    (psi:((complex->complex)->complex)->mat2->real) E.
        ~(N = 0) /\ FINITE B /\ findep E /\
        (!f. f IN E ==> cusp_form 2 (congruence_subgroup_0 N) f) /\
        (!A f. A IN congruence_subgroup_0 N /\
         cusp_form 2 (congruence_subgroup_0 N) f
               ==> eperiod f A = vsum B (\b. Cx(psi b A) * b f))
        ==> 2 * CARD E <= CARD B`,
  REPEAT GEN_TAC THEN INTRO_TAC "nz fin ind cu co" THEN
  SUBGOAL_THEN `FINITE (E:(complex->complex)->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[findep]; ALL_TAC] THEN
  SUBGOAL_THEN
   `2 * CARD (E:(complex->complex)->bool) = CARD (E CROSS (:bool))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[CARD_CROSS; FINITE_BOOL; CARD_BOOL; MULT_SYM];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL
   [`congruence_subgroup_0 N`; `(E:(complex->complex)->bool) CROSS (:bool)`;
    `B:((complex->complex)->complex)->bool`;
    `\p A. if SND p then Re(eperiod (FST p) A)
           else Im(eperiod (FST p) A)`;
    `psi:((complex->complex)->complex)->mat2->real`;
    `\p (b:(complex->complex)->complex).
        if SND p then Re(b (FST p)) else Im(b (FST p))`]
   REAL_SPAN_INDEPENDENT_CARD_LE) THEN
  BETA_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[FINITE_CROSS; FINITE_BOOL];
    ASM_REWRITE_TAC[];
    REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_UNIV] THEN
    MAP_EVERY X_GEN_TAC [`f:complex->complex`; `t:bool`; `A:mat2`] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[] THEN ASM_CASES_TAC `t:bool` THEN
    ASM_SIMP_TAC[RE_VSUM; IM_VSUM; RE_MUL_CX; IM_MUL_CX] THEN
    REWRITE_TAC[REAL_MUL_SYM];
    X_GEN_TAC `d:(complex->complex)#bool->real` THEN DISCH_TAC THEN
    MATCH_MP_TAC MODULAR_RE_IM_EPERIOD_INDEPENDENT THEN
    EXISTS_TAC `N:num` THEN ASM_REWRITE_TAC[]]) in
  let real_indep = prove
 (`!N (B:((complex->complex)->complex)->bool)
    (psi:((complex->complex)->complex)->mat2->real) E.
        ~(N = 0) /\ FINITE B /\ findep E /\
        (!f. f IN E ==> cusp_form 2 (congruence_subgroup_0 N) f) /\
        CARD B <= 2 * CARD E /\
        (!A f. A IN congruence_subgroup_0 N /\
         cusp_form 2 (congruence_subgroup_0 N) f
               ==> eperiod f A = vsum B (\b. Cx(psi b A) * b f))
        ==> !c. (!f. f IN E ==> vsum B (\b. Cx(c b) * b f) = Cx(&0))
                ==> !b. b IN B ==> c b = &0`,
  REPEAT GEN_TAC THEN INTRO_TAC "nz fin ind cu le co" THEN
  SUBGOAL_THEN `FINITE (E:(complex->complex)->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[findep]; ALL_TAC] THEN
  X_GEN_TAC `c:((complex->complex)->complex)->real` THEN
  INTRO_TAC "rel" THEN
  X_GEN_TAC `b0:(complex->complex)->complex` THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!(f:complex->complex) t. f IN E
          ==> sum B (\b. c b * (if t then Re(b f) else Im(b f))) = &0`
  (LABEL_TAC "rel2") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "rel" (MP_TAC o C MP (ASSUME `(f:complex->complex) IN E`) o
      SPEC `f:complex->complex`) THEN
    DISCH_THEN(fun th -> MP_TAC(AP_TERM `Re` th) THEN
                         MP_TAC(AP_TERM `Im` th)) THEN
    ASM_SIMP_TAC[RE_VSUM; IM_VSUM; RE_MUL_CX; IM_MUL_CX; RE_CX; IM_CX] THEN
    ASM_CASES_TAC `t:bool` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(CARD (B:((complex->complex)->complex)->bool) = 0)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[CARD_EQ_0] THEN ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `CARD((E:(complex->complex)->bool) CROSS (:bool)) <=
    CARD((B:((complex->complex)->complex)->bool) DELETE b0)`
  MP_TAC THENL
   [ALL_TAC;
    ASM_SIMP_TAC[CARD_CROSS; FINITE_BOOL; CARD_BOOL; CARD_DELETE] THEN
    ASM_ARITH_TAC] THEN
  MATCH_MP_TAC(ISPECL
   [`congruence_subgroup_0 N`; `(E:(complex->complex)->bool) CROSS (:bool)`;
    `(B:((complex->complex)->complex)->bool) DELETE b0`;
    `\p A. if SND p then Re(eperiod (FST p) A)
           else Im(eperiod (FST p) A)`;
    `\b A. (psi:((complex->complex)->complex)->mat2->real) b A -
           c b / c b0 * psi b0 A`;
    `\p (b:(complex->complex)->complex).
        if SND p then Re(b (FST p)) else Im(b (FST p))`]
   REAL_SPAN_INDEPENDENT_CARD_LE) THEN
  BETA_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[FINITE_CROSS; FINITE_BOOL];
    ASM_SIMP_TAC[FINITE_DELETE];
    REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_UNIV] THEN
    MAP_EVERY X_GEN_TAC [`f:complex->complex`; `t:bool`; `A:mat2`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `(if t then Re(eperiod f A) else Im(eperiod f A)) =
      sum B (\i. (if t then Re(i f) else Im(i f)) * psi i A)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[] THEN ASM_CASES_TAC `t:bool` THEN
      ASM_SIMP_TAC[RE_VSUM; IM_VSUM; RE_MUL_CX; IM_MUL_CX] THEN
      REWRITE_TAC[REAL_MUL_SYM];
      ALL_TAC] THEN
    USE_THEN "rel2" (ASSUME_TAC o C MP (ASSUME `(f:complex->complex) IN E`) o
      SPECL [`f:complex->complex`; `t:bool`]) THEN
    ASM_SIMP_TAC[SUM_DELETE] THEN
    SUBGOAL_THEN
     `sum B (\i. (if t then Re(i (f:complex->complex)) else Im(i f)) *
                 (psi i A - c i / c b0 * psi b0 A)) =
      sum B (\i. (if t then Re(i f) else Im(i f)) * psi i (A:mat2)) -
      psi b0 A / c b0 *
      sum B (\i. c i * (if t then Re(i f) else Im(i f)))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM SUM_LMUL; GSYM SUM_SUB] THEN
      MATCH_MP_TAC SUM_EQ THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
      REWRITE_TAC[real_div] THEN CONV_TAC REAL_RING;
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `~(c (b0:(complex->complex)->complex) = &0:real)` THEN
      CONV_TAC REAL_FIELD];
    X_GEN_TAC `d:(complex->complex)#bool->real` THEN DISCH_TAC THEN
    MATCH_MP_TAC MODULAR_RE_IM_EPERIOD_INDEPENDENT THEN
    EXISTS_TAC `N:num` THEN ASM_REWRITE_TAC[]]) in
  let real_span = prove
 (`!N (B:((complex->complex)->complex)->bool) E.
        ~(N = 0) /\ FINITE B /\ B SUBSET gamma0_period_lattice N /\
        fbasis {f | cusp_form 2 (congruence_subgroup_0 N) f} E /\
        CARD B = 2 * CARD E /\
        (!c. (!f. f IN E ==> vsum B (\b. Cx(c b) * b f) = Cx(&0))
             ==> !b. b IN B ==> c b = &0)
        ==> !lam. (!f g a. cusp_form 2 (congruence_subgroup_0 N) f /\
                           cusp_form 2 (congruence_subgroup_0 N) g
                           ==> lam(\z. f z + g z) = lam f + lam g /\
                               lam(\z. a * f z) = a * lam f) /\
                  (!f g. cusp_form 2 (congruence_subgroup_0 N) f /\
                         cusp_form 2 (congruence_subgroup_0 N) g /\
                         (!z. z IN upper_halfplane ==> f z = g z)
                         ==> lam f = lam g)
                  ==> ?c. !f. cusp_form 2 (congruence_subgroup_0 N) f
                              ==> lam f = vsum B (\b. Cx(c b) * b f)`,
  REPEAT GEN_TAC THEN INTRO_TAC "nz fin sub bas card ind" THEN
  X_GEN_TAC `lam:(complex->complex)->complex` THEN INTRO_TAC "lin resp" THEN
  SUBGOAL_THEN
   `FINITE (E:(complex->complex)->bool) /\
    (!f. f IN E ==> cusp_form 2 (congruence_subgroup_0 N) f)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "bas" MP_TAC THEN
    REWRITE_TAC[fbasis; findep; SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b. b IN B
        ==>
        (!f g. cusp_form 2 (congruence_subgroup_0 N) f /\
         cusp_form 2 (congruence_subgroup_0 N) g
                   ==> b(\z. f z + g z) = b f + b g) /\
            (!f a. cusp_form 2 (congruence_subgroup_0 N) f
             ==> b(\z. a * f z) = a * b f) /\
            (!f g. cusp_form 2 (congruence_subgroup_0 N) f /\
             cusp_form 2 (congruence_subgroup_0 N) g /\
                   (!z. z IN upper_halfplane ==> f z = g z)
                   ==> b f = b g)`
  (LABEL_TAC "blin") THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC GAMMA0_PERIOD_LATTICE_LINEAR_UHP THEN ASM SET_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `J = ((lam:(complex->complex)->complex),F) INSERT
        IMAGE (\b:(complex->complex)->complex. (b,T)) B` THEN
  SUBGOAL_THEN `FINITE (J:((complex->complex)->complex)#bool->bool) /\
                CARD J = CARD (B:((complex->complex)->complex)->bool) + 1`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "J" THEN
    ASM_SIMP_TAC[FINITE_INSERT; FINITE_IMAGE; CARD_CLAUSES] THEN
    REWRITE_TAC[IN_IMAGE; PAIR_EQ] THEN
    MATCH_MP_TAC(ARITH_RULE `a = b ==> SUC a = b + 1`) THEN
    ASM_SIMP_TAC[CARD_IMAGE_INJ; PAIR_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`(E:(complex->complex)->bool) CROSS (:bool)`;
    `J:((complex->complex)->complex)#bool->bool`;
    `\(j:((complex->complex)->complex)#bool) (k:(complex->complex)#bool).
        if SND k then Re(FST j (FST k)) else Im(FST j (FST k))`]
   REAL_LIN_DEP_FINITE_SET) THEN
  ASM_SIMP_TAC[FINITE_CROSS; FINITE_BOOL; CARD_CROSS; CARD_BOOL] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `cc:((complex->complex)->complex)#bool->real`
   (CONJUNCTS_THEN2 (LABEL_TAC "nt") (LABEL_TAC "eq"))) THEN
  SUBGOAL_THEN
   `!g:((complex->complex)->complex)#bool->real.
      sum J g = g((lam:(complex->complex)->complex),F) + sum B (\b. g(b,T))`
  (LABEL_TAC "sJ") THENL
   [GEN_TAC THEN EXPAND_TAC "J" THEN
    SUBGOAL_THEN `~(((lam:(complex->complex)->complex),F) IN
                    IMAGE (\b:(complex->complex)->complex. (b,T)) B)`
    ASSUME_TAC THENL [REWRITE_TAC[IN_IMAGE; PAIR_EQ]; ALL_TAC] THEN
    ASM_SIMP_TAC[SUM_CLAUSES; FINITE_IMAGE] THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL [`\b:(complex->complex)->complex. (b,T)`;
                   `g:((complex->complex)->complex)#bool->real`;
                   `B:((complex->complex)->complex)->bool`] SUM_IMAGE) THEN
    SIMP_TAC[PAIR_EQ; o_DEF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. f IN E
        ==> Cx(cc((lam:(complex->complex)->complex),F)) * lam f +
            vsum B (\b. Cx(cc(b,T)) * b f) = Cx(&0)`
  (LABEL_TAC "eqc") THENL
   [X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN
    USE_THEN "eq" (fun th ->
      MP_TAC(SPEC `(f:complex->complex),T` th) THEN
      MP_TAC(SPEC `(f:complex->complex),F` th)) THEN
    REWRITE_TAC[IN_CROSS; IN_UNIV; ASSUME `(f:complex->complex) IN E`] THEN
    BETA_TAC THEN USE_THEN "sJ" (fun th -> REWRITE_TAC[th]) THEN
    BETA_TAC THEN REWRITE_TAC[FST; SND] THEN REPEAT DISCH_TAC THEN
    REWRITE_TAC[COMPLEX_EQ; RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_CX;
                IM_MUL_CX] THEN
    ASM_SIMP_TAC[RE_VSUM; IM_VSUM; RE_MUL_CX; IM_MUL_CX];
    ALL_TAC] THEN
  ASM_CASES_TAC `cc((lam:(complex->complex)->complex),F) = &0:real` THENL
   [USE_THEN "nt" (X_CHOOSE_THEN `j0:((complex->complex)->complex)#bool`
      STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `!b. b IN B ==> cc((b:(complex->complex)->complex),T) = &0:real`
    ASSUME_TAC THENL
     [USE_THEN "ind" (MP_TAC o BETA_RULE o
        SPEC `\b:(complex->complex)->complex. cc(b,T):real`) THEN
      DISCH_THEN MATCH_MP_TAC THEN
      X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN
      USE_THEN "eqc" (MP_TAC o C MP (ASSUME `(f:complex->complex) IN E`) o
        SPEC `f:complex->complex`) THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_LID];
      ALL_TAC] THEN
    UNDISCH_TAC `(j0:((complex->complex)->complex)#bool) IN J` THEN
    EXPAND_TAC "J" THEN REWRITE_TAC[IN_INSERT; IN_IMAGE] THEN
    STRIP_TAC THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `\b:(complex->complex)->complex.
      --((cc:((complex->complex)->complex)#bool->real)(b,T) /
         cc((lam:(complex->complex)->complex),F))` THEN
  MP_TAC(ISPECL
   [`{f:complex->complex | cusp_form 2 (congruence_subgroup_0 N) f}`;
    `E:(complex->complex)->bool`;
    `\f:complex->complex.
       Cx(cc((lam:(complex->complex)->complex),F)) * lam f +
       vsum B (\b. Cx(cc(b,T)) * b f)`]
   FBASIS_LINEAR_FUNCTIONAL_EQ_ZERO) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; FSPACE_CUSP_GAMMA0] THEN BETA_TAC THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
     [SUBGOAL_THEN
       `vsum B (\b. Cx(cc(b,T)) *
                   b (\z:complex. (f:complex->complex) z + g z)) =
        vsum B (\b. Cx(cc(b,T)) * b f) + vsum B (\b. Cx(cc(b,T)) * b g)`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[GSYM VSUM_ADD] THEN MATCH_MP_TAC VSUM_EQ THEN
        REPEAT STRIP_TAC THEN BETA_TAC THEN ASM_SIMP_TAC[] THEN
        CONV_TAC COMPLEX_RING;
        ASM_SIMP_TAC[] THEN CONV_TAC COMPLEX_RING];
      SUBGOAL_THEN
       `vsum B (\b. Cx(cc(b,T)) *
                   b (\z:complex. (a:complex) * (f:complex->complex) z)) =
        a * vsum B (\b. Cx(cc(b,T)) * b f)`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL] THEN MATCH_MP_TAC VSUM_EQ THEN
        REPEAT STRIP_TAC THEN BETA_TAC THEN ASM_SIMP_TAC[] THEN
        CONV_TAC COMPLEX_RING;
        USE_THEN "lin" (MP_TAC o
          C MP (CONJ (ASSUME `cusp_form 2 (congruence_subgroup_0 N) f`)
                     (ASSUME `cusp_form 2 (congruence_subgroup_0 N) f`)) o
          SPECL [`f:complex->complex`; `f:complex->complex`; `a:complex`]) THEN
        DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN CONV_TAC COMPLEX_RING];
      BINOP_TAC THENL
       [AP_TERM_TAC THEN USE_THEN "resp" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC VSUM_EQ THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
      AP_TERM_TAC THEN ASM_SMT_TAC[]];
    DISCH_TAC THEN X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `f:complex->complex`) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `vsum B (\b. Cx(--(cc(b,T) / cc((lam:(complex->complex)->complex),F))) *
                 b (f:complex->complex)) =
      --(inv(Cx(cc(lam,F))) * vsum B (\b. Cx(cc(b,T)) * b f))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; GSYM VSUM_NEG] THEN
      MATCH_MP_TAC VSUM_EQ THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
      REWRITE_TAC[CX_NEG; CX_DIV; complex_div] THEN CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    UNDISCH_TAC `~(cc((lam:(complex->complex)->complex),F) = &0:real)` THEN
    REWRITE_TAC[GSYM CX_INJ] THEN CONV_TAC COMPLEX_FIELD]) in
  prove
 (`!N. ~(N = 0)
       ==> ?B. FINITE B /\ B SUBSET gamma0_period_lattice N /\
               (!x. x IN gamma0_period_lattice N
                    ==> ?c:((complex->complex)->complex)->int.
                          !f. cusp_form 2 (congruence_subgroup_0 N) f
                              ==> x f = vsum B (\b. Cx(real_of_int(c b)) *
                                                    b f)) /\
               (!c:((complex->complex)->complex)->real.
                    (!f. cusp_form 2 (congruence_subgroup_0 N) f
                         ==> vsum B (\b. Cx(c b) * b f) = Cx(&0))
                    ==> !b. b IN B ==> c b = &0) /\
               (!lam. (!f g a. cusp_form 2 (congruence_subgroup_0 N) f /\
                               cusp_form 2 (congruence_subgroup_0 N) g
                               ==> lam(\z. f z + g z) = lam f + lam g /\
                                   lam(\z. a * f z) = a * lam f) /\
                      (!f g. cusp_form 2 (congruence_subgroup_0 N) f /\
                             cusp_form 2 (congruence_subgroup_0 N) g /\
                             (!z. z IN upper_halfplane ==> f z = g z)
                             ==> lam f = lam g)
                      ==> ?c:((complex->complex)->complex)->real.
                            !f. cusp_form 2 (congruence_subgroup_0 N) f
                                ==> lam f = vsum B (\b. Cx(c b) * b f))`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `N:num` GAMMA0_PERIOD_LATTICE_INTEGER_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:((complex->complex)->complex)->bool`
    STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `B:((complex->complex)->complex)->bool` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`N:num`; `B:((complex->complex)->complex)->bool`]
    coords) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `psi:((complex->complex)->complex)->mat2->real`
    STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`N:num`; `2`] GAMMA0_CUSP_FORMS_FINITE_DIM) THEN
  ASM_REWRITE_TAC[fspace_finite_dim] THEN
  DISCH_THEN(X_CHOOSE_THEN `E:(complex->complex)->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `findep E /\ (!f. f IN E ==> cusp_form 2 (congruence_subgroup_0 N) f)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `fbasis {f | cusp_form 2 (congruence_subgroup_0 N) f} E` THEN
    REWRITE_TAC[fbasis; SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `fdim {f | cusp_form 2 (congruence_subgroup_0 N) f} =
       CARD(E:(complex->complex)->bool)`
  ASSUME_TAC
  THENL
   [MATCH_MP_TAC FDIM_BASIS THEN ASM_REWRITE_TAC[FSPACE_CUSP_GAMMA0];
    ALL_TAC] THEN
  MP_TAC(SPECL [`N:num`; `B:((complex->complex)->complex)->bool`;
                `psi:((complex->complex)->complex)->mat2->real`]
    card_le) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`N:num`; `B:((complex->complex)->complex)->bool`;
                `psi:((complex->complex)->complex)->mat2->real`;
                `E:(complex->complex)->bool`] card_ge) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `CARD(B:((complex->complex)->complex)->bool) =
    2 * CARD(E:(complex->complex)->bool)`
  ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`N:num`; `B:((complex->complex)->complex)->bool`;
                `psi:((complex->complex)->complex)->mat2->real`;
                `E:(complex->complex)->bool`] real_indep) THEN
  ASM_REWRITE_TAC[LE_REFL] THEN DISCH_THEN(LABEL_TAC "ri") THEN
  CONJ_TAC THENL
   [X_GEN_TAC `c:((complex->complex)->complex)->real` THEN DISCH_TAC THEN
    USE_THEN "ri" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC real_span THEN
    EXISTS_TAC `E:(complex->complex)->bool` THEN ASM_REWRITE_TAC[]]);;

the_interface := modcurve_periodbasis_saved_interface;;
