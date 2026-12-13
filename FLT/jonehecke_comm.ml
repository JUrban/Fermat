(* ========================================================================== *)
(* Hecke compositum degrees on X_1(M): the q-expansion map along l sends the *)
(* function field of X_1(M) into that of X_1(M) INTER X_0(Ml), and for       *)
(* coprime l, l' the compositum of FF(Gamma1 M INTER Gamma0(Ml)) with the    *)
(* l-expanded FF(Gamma1 M INTER Gamma0(Ml')) has the product degree over the *)
(* l-expanded FF(Gamma1 M), over any field l with a map from Q (by base      *)
(* change to Q and C, an upper bound by the compositum and the index, a      *)
(* lower bound by j(q^(lMl'))).                                              *)
(*                                                                            *)
(* Theorems:                                                                 *)
(*   QEXPAND_IMAGE_INT_FORM_RATIOS_C_SUBSET                                  *)
(*   RELFINRANK_X1_HECKE_COMPOSITUM_EQ_MUL                                   *)
(*                                                                            *)
(* General lemmas and helpers (top-level):                                   *)
(* MODULAR_FORM_DILATE_STRETCH, IS_INTEGRAL_QEXP_DILATE,                      *)
(* GAMMA1_EQ_MUL_GAMMA1_INTER_GAMMA0_COPRIME,                                 *)
(* RIGHT_COSETS_CARD_LE_OF_MUL_DECOMPOSITION,                                 *)
(* GAMMA1_INTER_GAMMA0_INDEX_LE_COPRIME, POLY_RING_SUBFIELD_TRANSFER,         *)
(* EXTENSION_DEGREE_SIMPLE_ANTIMONO, COMPOSITUM_EXTENSION_DEGREE_LE_CHAR0,    *)
(* QEXPAND_MODULAR_JQ_IN_INT_FORM_RATIOS_C,                                   *)
(* QEXP_FUNCTION_FIELD_C_SUBSET_FORM_RATIO_FIELD,                             *)
(* FORM_RATIO_FIELD_GAMMA1_SUBSET_QEXP_FUNCTION_FIELD_C,                      *)
(* EXTENSION_DEGREE_SUBFIELD_LE,                                              *)
(* QEXP_FUNCTION_FIELD_C_GAMMA1_DEGREE_LE_INDEX, GAMMA1_INTER_GAMMA0_STRETCH, *)
(* QEXP_FUNCTION_FIELD_C_QEXPAND_SUBSET, LAURENT_BASE_CHANGE_QEXPAND_ADJOIN,  *)
(* LAURENT_BASE_CHANGE_SUP, INT_FORM_RATIOS_C_SUBSET_LAURENT,                 *)
(* QEXPAND_ADJOIN_EXTENSION_DEGREE, QEXPAND_MODULAR_JQ_IN_QEXPAND_ADJOIN,     *)
(* REL_INDEX_GAMMA0_LE_EXTENSION_DEGREE_C, X1_HECKE_COMPOSITUM_DEGREE_MUL_C,  *)
(* LAURENT_BASE_CHANGE_X1_HECKE_DEGREES. No new definitions.                  *)
(*                                                                            *)
(* Local copies (sources not in the closure of this file): the Cx             *)
(* homomorphism proof in FORM_RATIO_FIELD_GAMMA1_SUBSET_QEXP_FUNCTION_FIELD_C *)
(* and RELFINRANK_X1_HECKE_COMPOSITUM_EQ_MUL                                  *)
(* (RING_HOMOMORPHISM_RATIONAL_COMPLEX_CX, FLT/modcurve_unitseries.ml);       *)
(* EXTENSION_DEGREE_EMBEDDED_SUBFIELDS (FLT/brauer_reciprocity.ml) in         *)
(* QEXPAND_ADJOIN_EXTENSION_DEGREE; RING_CHAR_LAURENT_FIELD                   *)
(* (FLT/modcurve_tateorigin.ml) in X1_HECKE_COMPOSITUM_DEGREE_MUL_C.          *)
(* ========================================================================== *)

needs "Library/binomial.ml";;
needs "Library/iter.ml";;
needs "Library/frag.ml";;
needs "Library/wo.ml";;
needs "Library/card.ml";;
needs "Library/prime.ml";;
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
needs "Library/pocklington.ml";;
needs "Library/multiplicative.ml";;
needs "Examples/mangoldt.ml";;
needs "100/dirichlet.ml";;
needs "Library/ringtheory.ml";;
needs "Library/ring_groups.ml";;
needs "Library/integer.ml";;
needs "Library/ring_det.ml";;
needs "Library/fieldtheory.ml";;
needs "Library/isum.ml";;
needs "Library/primitive.ml";;
needs "EC/misc.ml";;
needs "EC/weierstrass.ml";;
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
needs "100/sqrt.ml";;
needs "Multivariate/lpspaces.ml";;
needs "100/fourier.ml";;
needs "Algebra/integral.ml";;
needs "Algebra/nullstellensatz.ml";;
needs "Algebra/dimension.ml";;
needs "Permutation/morelist.ml";;
needs "Permutation/permuted.ml";;
needs "Algebra/regular.ml";;
needs "Algebra/completelocal.ml";;
needs "Algebra/dvr.ml";;
needs "Algebra/flatness.ml";;
needs "Library/sl2z.ml";;
needs "Algebra/hopf.ml";;
needs "FLT/mf_group.ml";;
needs "FLT/modcurve_laurent.ml";;
needs "FLT/modcurve_x0.ml";;
needs "FLT/modcurve_x1.ml";;
needs "FLT/mf_gammah.ml";;
needs "FLT/mf_levelaut.ml";;
needs "FLT/modcurve_phi.ml";;
needs "FLT/jonehecke.ml";;
needs "FLT/modcurve_relrank.ml";;
needs "FLT/modcurve_degreebc.ml";;
needs "FLT/mf_xhqexpratio.ml";;

let jonehecke_comm_saved_interface = !the_interface;;
prioritize_real();;

(* Modular and cusp forms stretched by l (f(l z)) under an entrywise group    *)
(* condition.                                                                 *)

let MODULAR_FORM_DILATE_STRETCH = prove
 (`!w G G' l (f:complex->complex).
        G SUBSET group_carrier modular_group /\
            G' SUBSET group_carrier modular_group /\ ~(l = 0) /\
        (!A. A IN G'
             ==> ?B. B IN G /\ B$1$1 = A$1$1 /\
                     B$1$2 = &l * A$1$2 /\
                     &l * B$2$1 = A$2$1 /\ B$2$2 = A$2$2)
        ==> (modular_form w G f
             ==> modular_form w G' (\z. f(Cx(&l) * z))) /\
            (cusp_form w G f ==> cusp_form w G' (\z. f(Cx(&l) * z)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM(SPEC `w:num` SLASH_DILATE)] THEN
  MATCH_MP_TAC MODULAR_FORM_SLASH_CONJ THEN
  ASM_REWRITE_TAC[INTEGER_MATRIX_DET_MAT2; INT_MUL_RID; INT_MUL_RZERO;
                  INT_SUB_RZERO;
                  INT_OF_NUM_LT] THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[FORALL_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o C MATCH_MP th)) THEN
  DISCH_THEN(X_CHOOSE_THEN `B:mat2` MP_TAC) THEN
  SPEC_TAC(`B:mat2`,`B:mat2`) THEN REWRITE_TAC[FORALL_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a':int`; `b':int`; `c':int`; `d':int`] THEN
  REWRITE_TAC[RING_MAT2_COMPONENT] THEN STRIP_TAC THEN
  EXISTS_TAC `(ring_mat2 a' b' c' d':mat2)` THEN
  ASM_REWRITE_TAC[INTEGER_MATRIX_MUL_MAT2; MAT2_EQ] THEN
  REPEAT CONJ_TAC THEN ASM_INT_ARITH_TAC);;

(* The stretched form has the stretched integral q-expansion.                 *)

let IS_INTEGRAL_QEXP_DILATE = prove
 (`!w G (f:complex->complex) l (p:(1->num)->int).
        ring_mat2 (&1) (&1) (&0) (&1) IN G /\ modular_form w G f /\ ~(l = 0) /\
        is_integral_qexp f p
        ==> is_integral_qexp (\z. f(Cx(&l) * z))
              (\m. if l divides m one then p (\v:1. m one DIV l) else &0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IS_INTEGRAL_QEXP] THEN STRIP_TAC THEN
  SUBGOAL_THEN `qexp1 (f:complex->complex)` ASSUME_TAC THENL
   [ASM_MESON_TAC[QEXP1_MODULAR_FORM_TPOW]; ALL_TAC] THEN
  MP_TAC(SPECL [`l:num`; `f:complex->complex`]
    QCOEFF_COMP_HECKE_DIAG_MATRIX) THEN
  ASM_REWRITE_TAC[MOEBIUS_HECKE_DIAG_MATRIX] THEN
  DISCH_THEN SUBST1_TAC THEN X_GEN_TAC `n:num` THEN
  REWRITE_TAC[qexpand] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[int_of_num_th]);;

(* The q-expansion map along l sends the integral form ratios of G into      *)
(* those of G'.                                                              *)

let QEXPAND_IMAGE_INT_FORM_RATIOS_C_SUBSET = prove
 (`!(k:A ring) G G' l.
        field k /\ G SUBSET group_carrier modular_group /\
            G' SUBSET group_carrier modular_group /\
        ring_mat2 (&1) (&1) (&0) (&1) IN G /\ ~(l = 0) /\
        (!A. A IN G'
             ==> ?B. B IN G /\ B$1$1 = A$1$1 /\
                     B$1$2 = &l * A$1$2 /\
                     &l * B$2$1 = A$2$1 /\ B$2$2 = A$2$2)
        ==> IMAGE (laurent_qexpand k l) (int_form_ratios_c k G) SUBSET
            int_form_ratios_c k G'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; INT_FORM_RATIOS_C; IN_ELIM_THM] THEN
  GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `w:num` (X_CHOOSE_THEN `f:complex->complex`
   (X_CHOOSE_THEN `g:complex->complex` (X_CHOOSE_THEN `pf:(1->num)->int`
   (X_CHOOSE_THEN `pg:(1->num)->int` STRIP_ASSUME_TAC))))) THEN
  MAP_EVERY EXISTS_TAC
   [`w:num`; `\z. (f:complex->complex)(Cx(&l) * z)`;
    `\z. (g:complex->complex)(Cx(&l) * z)`;
    `\m. if l divides m one then (pf:(1->num)->int) (\v:1. m one DIV l)
         else &0`;
    `\m. if l divides m one then (pg:(1->num)->int) (\v:1. m one DIV l)
         else &0`] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:num`; `pf:(1->num)->int`;
    `pg:(1->num)->int`] LAURENT_QEXPAND_DIV_INT_SERIES_C) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY (fun t ->
    MP_TAC(ISPECL [`w:num`; `G:mat2->bool`; `G':mat2->bool`; `l:num`; t]
      MODULAR_FORM_DILATE_STRETCH) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC)
   [`f:complex->complex`; `g:complex->complex`] THEN
  MAP_EVERY (fun (t,u) ->
    MP_TAC(ISPECL [`w:num`; `G:mat2->bool`; t; `l:num`; u]
      IS_INTEGRAL_QEXP_DILATE) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC)
   [`f:complex->complex`,`pf:(1->num)->int`;
    `g:complex->complex`,`pg:(1->num)->int`] THEN
  ASM_REWRITE_TAC[]);;

(* Gamma1(M) = (Gamma1 M INTER Gamma0(Ml)).(Gamma1 M INTER Gamma0(Ml')) for   *)
(* coprime l, l'.                                                             *)

let GAMMA1_EQ_MUL_GAMMA1_INTER_GAMMA0_COPRIME = prove
 (`!M l l' g.
        ~(l = 0) /\ coprime(l,l') /\ g IN congruence_subgroup_1 M
        ==> ?a b. a IN
            congruence_subgroup_1 M INTER congruence_subgroup_0 (M * l) /\
                  b IN
                      congruence_subgroup_1 M INTER
                          congruence_subgroup_0 (M * l') /\
                              g = ring_matrix_mul integer_ring a b`,
  REPEAT GEN_TAC THEN SPEC_TAC(`g:mat2`,`g:mat2`) THEN
  REWRITE_TAC[FORALL_MAT2; IN_INTER; IN_GAMMA1; IN_CONGRUENCE_SUBGROUP_0_MAT2;
              num_coprime] THEN
  MAP_EVERY X_GEN_TAC [`A:int`; `B:int`; `C:int`; `D:int`] THEN STRIP_TAC THEN
  UNDISCH_TAC `&M divides (C:int)` THEN REWRITE_TAC[int_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:int` SUBST_ALL_TAC) THEN
  MP_TAC(ISPECL [`&l:int`; `D:int`; `&M * c:int`]
    INT_COPRIME_ADD_MUL_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[INT_OF_NUM_EQ] THEN
    UNDISCH_TAC `A * D - B * (&M * c):int = &1` THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN INTEGER_TAC;
    DISCH_THEN(X_CHOOSE_TAC `t:int`)] THEN
  MP_TAC(ISPECL [`(D + t * (&M * c)) * &l':int`; `--c:int`; `&l:int`]
    INT_CONG_SOLVE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[INT_COPRIME_LMUL] THEN
    ASM_MESON_TAC[INT_COPRIME_SYM];
    DISCH_THEN(X_CHOOSE_TAC `s:int`)] THEN
  MAP_EVERY EXISTS_TAC
   [`(ring_mat2 (A + (B + t * A) * (&M * &l' * s)) (B + t * A)
      (&M * c + (D + t * (&M * c)) * (&M * &l' * s)) (D + t * (&M * c)):mat2)`;
    `(ring_mat2 (&1) (--t) (--(&M * &l' * s)) (&1 + &M * &l' * s * t):mat2)`]
    THEN
  REWRITE_TAC[IN_GAMMA1; IN_CONGRUENCE_SUBGROUP_0_MAT2;
              INTEGER_MATRIX_MUL_MAT2; MAT2_EQ; GSYM INT_OF_NUM_MUL] THEN
  REPEAT CONJ_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
    let c = concl th in
    not(is_neg c) && not(can (term_match [] `coprime(x:int,y)`) c)))) THEN
  POP_ASSUM_LIST(K ALL_TAC) THEN INTEGER_TAC);;

(* A coset count bound from a product decomposition K = A.B.                  *)

let RIGHT_COSETS_CARD_LE_OF_MUL_DECOMPOSITION = prove
 (`!G K A (B:A->bool).
        K subgroup_of G /\ A subgroup_of G /\ B subgroup_of G /\
        (!g. g IN K ==> ?a b. a IN A /\ b IN B /\ g = group_mul G a b) /\
        FINITE (IMAGE (right_coset G (A INTER B)) A)
        ==> CARD (IMAGE (right_coset G B) K) <=
            CARD (IMAGE (right_coset G (A INTER B)) A)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LE_TRANS THEN
  EXISTS_TAC `CARD (IMAGE (group_setmul G (B:A->bool))
                (IMAGE (right_coset G (A INTER B)) A))` THEN
  ASM_SIMP_TAC[CARD_IMAGE_LE] THEN MATCH_MP_TAC CARD_SUBSET THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; GSYM IMAGE_o] THEN
  REWRITE_TAC[IN_IMAGE; o_THM] THEN
  X_GEN_TAC `g:A` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `group_inv G (g:A)`) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[subgroup_of]; ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(a:A) IN group_carrier G /\ (b:A) IN group_carrier G /\
                (g:A) IN group_carrier G`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(g:A) = group_mul G (group_inv G b) (group_inv G a)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o AP_TERM `group_inv G:A->A`) THEN
    ASM_SIMP_TAC[GROUP_INV_INV; GROUP_INV_MUL];
    ALL_TAC] THEN
  EXISTS_TAC `group_inv G (a:A)` THEN
  CONJ_TAC THENL [ALL_TAC; ASM_MESON_TAC[subgroup_of]] THEN
  SUBGOAL_THEN `(A INTER B:A->bool) SUBSET group_carrier G /\
                (B:A->bool) SUBSET group_carrier G /\
                ~((A INTER B:A->bool) = {})`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_INTER] THEN
    ASM_SMT_TAC[subgroup_of; SUBSET; IN_INTER];
    ALL_TAC] THEN
  REWRITE_TAC[right_coset] THEN
  ASM_SIMP_TAC[GROUP_SETMUL_ASSOC; SING_SUBSET; GROUP_INV] THEN
  SUBGOAL_THEN `group_setmul G B (A INTER B:A->bool) = B` SUBST1_TAC THENL
   [MATCH_MP_TAC GROUP_SETMUL_RSUBSET THEN ASM_REWRITE_TAC[INTER_SUBSET];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM right_coset] THEN
  ASM_SIMP_TAC[RIGHT_COSET_EQ; GROUP_INV; GROUP_MUL] THEN
  ASM_SIMP_TAC[group_div; GROUP_INV_INV; GROUP_INV; GSYM GROUP_MUL_ASSOC;
               GROUP_MUL_LINV; GROUP_MUL_RID] THEN
  ASM_MESON_TAC[subgroup_of]);;

(* The index comparison I' <= I for coprime l, l'.                            *)

let GAMMA1_INTER_GAMMA0_INDEX_LE_COPRIME = prove
 (`!M l l'.
        ~(M = 0) /\ ~(l = 0) /\ ~(l' = 0) /\ coprime(l,l')
        ==> CARD (IMAGE (right_coset modular_group
                           (congruence_subgroup_1 M INTER
                            congruence_subgroup_0 (M * l')))
                                (congruence_subgroup_1 M)) <=
            CARD (IMAGE (\A. right_coset modular_group
                               (congruence_subgroup_0 (l * (M * l')) INTER
                                (congruence_subgroup_1 M INTER
                                 congruence_subgroup_0 (M * l))) A)
                        (congruence_subgroup_1 M INTER
                         congruence_subgroup_0 (M * l)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `congruence_subgroup_0 (l * (M * l')) INTER
       (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * l)) =
    (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * l)) INTER
        (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * l'))`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; FORALL_MAT2; IN_INTER; IN_GAMMA1;
                IN_CONGRUENCE_SUBGROUP_0_MAT2;
                GSYM INT_OF_NUM_MUL] THEN
    UNDISCH_TAC `coprime(l:num,l')` THEN REWRITE_TAC[num_coprime] THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN INTEGER_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN congruence_subgroup_1 M
        ==> ?a b. a IN
            congruence_subgroup_1 M INTER congruence_subgroup_0 (M * l) /\
                  b IN
                      congruence_subgroup_1 M INTER
                          congruence_subgroup_0 (M * l') /\
                              g = ring_matrix_mul integer_ring a b`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC GAMMA1_EQ_MUL_GAMMA1_INTER_GAMMA0_COPRIME
    THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE (IMAGE (right_coset modular_group
       ((congruence_subgroup_1 M INTER congruence_subgroup_0 (M * l)) INTER
        (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * l'))))
       (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * l)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `group_cosets modular_group
        ((congruence_subgroup_1 M INTER congruence_subgroup_0 (M * l)) INTER
                             (congruence_subgroup_1 M INTER
                              congruence_subgroup_0 (M * l')))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SL2Z_COSETS_FINITE_SUPERGROUP THEN
      EXISTS_TAC `congruence_subgroup_1 (M * l * l')` THEN
      ASM_SIMP_TAC[FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1; MULT_EQ_0;
                   SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
                   SUBGROUP_OF_CONGRUENCE_SUBGROUP_0; SUBGROUP_OF_INTER] THEN
      REWRITE_TAC[SUBSET; FORALL_MAT2; IN_INTER; IN_GAMMA1;
                  IN_CONGRUENCE_SUBGROUP_0_MAT2;
                  GSYM INT_OF_NUM_MUL] THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN INTEGER_TAC;
      REWRITE_TAC[group_cosets; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      MESON_TAC[GAMMA1_SUBSET_SL2Z; SUBSET; IN_INTER]];
    ALL_TAC] THEN
  REWRITE_TAC[ETA_AX] THEN
  MATCH_MP_TAC RIGHT_COSETS_CARD_LE_OF_MUL_DECOMPOSITION THEN
  ASM_SIMP_TAC[SUBGROUP_OF_INTER; SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
               SUBGROUP_OF_CONGRUENCE_SUBGROUP_0;
               SL2Z_GROUP]);;

(* Polynomial rings over a subfield: transfer of membership.                  *)

let POLY_RING_SUBFIELD_TRANSFER = prove
 (`!(K1:A ring) K2 (E:B ring) h (x:1->B) p.
     ring_0 K1 = ring_0 K2 /\ ring_carrier K1 SUBSET ring_carrier K2 /\
     p IN ring_carrier(poly_ring K1 (:1))
     ==> p IN ring_carrier(poly_ring K2 (:1)) /\
         (p = poly_0 K2 <=> p = poly_0 K1) /\
         poly_deg K2 p = poly_deg K1 p /\
         poly_extend (K2,E) h x p = poly_extend (K1,E) h x p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[poly_0; poly_const; poly_deg; poly_extend] THEN
  UNDISCH_TAC `(p:(1->num)->A) IN ring_carrier(poly_ring (K1:A ring) (:1))` THEN
  REWRITE_TAC[POLY_RING; IN_ELIM_THM; ring_polynomial; ring_powerseries;
              poly_vars; SUBSET_UNIV] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[SUBSET]);;

(* Simple algebraic extensions: degree antimonotone in the base field.        *)

let EXTENSION_DEGREE_SIMPLE_ANTIMONO = prove
 (`!(E:A ring) K1 K2 x.
     field_extension(K1,E) I /\ field_extension(K2,E) I /\
     ring_carrier K1 SUBSET ring_carrier K2 /\ algebraic_over (K1,E) I x
     ==> algebraic_over (K2,E) I x /\
         extension_degree
          (K2,subring_generated E (x INSERT ring_carrier K2)) I <=
         extension_degree
          (K1,subring_generated E (x INSERT ring_carrier K1)) I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_0 K1 = ring_0 (K2:A ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension; ring_monomorphism; RING_HOMOMORPHISM_0;
                  I_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:A->A`; `K1:A ring`; `E:A ring`; `x:A`]
    MINIMAL_POLYNOMIAL) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`K1:A ring`; `K2:A ring`; `E:A ring`; `I:A->A`;
    `\v:1. (x:A)`; `minimal_polynomial (K1,E) I (x:A)`]
    POLY_RING_SUBFIELD_TRANSFER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `algebraic_over (K2,E) I (x:A)` ASSUME_TAC THENL
   [REWRITE_TAC[algebraic_over] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[algebraic_over];
      EXISTS_TAC `minimal_polynomial (K1,E) I (x:A)` THEN
      ASM_REWRITE_TAC[POLY_RING]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`I:A->A`; `K1:A ring`; `E:A ring`; `x:A`]
    EXTENSION_DEGREE_SIMPLE) THEN
  MP_TAC(ISPECL [`I:A->A`; `K2:A ring`; `E:A ring`; `x:A`]
    EXTENSION_DEGREE_SIMPLE) THEN
  ASM_REWRITE_TAC[IMAGE_I] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  MP_TAC(ISPECL [`I:A->A`; `K2:A ring`; `E:A ring`; `x:A`;
    `minimal_polynomial (K1,E) I (x:A)`] MINIMAL_POLYNOMIAL_DEG_LE) THEN
  ASM_REWRITE_TAC[]);;

(* Compositum bound in characteristic 0 (primitive element): finite, and      *)
(* degree at most [b:q].                                                      *)

let COMPOSITUM_EXTENSION_DEGREE_LE_CHAR0 = prove
 (`!(E:A ring) q a b.
     field E /\ ring_char E = 0 /\
     ring_carrier(subfield_generated E q) SUBSET
     ring_carrier(subfield_generated E a) /\
     ring_carrier(subfield_generated E q) SUBSET
     ring_carrier(subfield_generated E b) /\
     finite_extension(subfield_generated E q,subfield_generated E b) I
     ==> finite_extension(subfield_generated E a,
                          subfield_generated E (a UNION b)) I /\
         extension_degree(subfield_generated E a,
                          subfield_generated E (a UNION b)) I <=
         extension_degree(subfield_generated E q,subfield_generated E b) I`,
  REPEAT GEN_TAC THEN
  MAP_EVERY ABBREV_TAC
   [`QF = subfield_generated (E:A ring) q`;
    `AF = subfield_generated (E:A ring) a`;
    `BF = subfield_generated (E:A ring) b`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `field_extension(QF,E) (I:A->A) /\ field_extension(AF,E) I /\
                field_extension(BF,E) I /\ field_extension(QF,BF) I /\
                ring_char QF = 0`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["QF"; "AF"; "BF"] THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED;
        RING_CHAR_SUBFIELD_GENERATED;
                 FIELD_EXTENSION_SUBFIELD_GENERATED_SUBSET] THEN
    ASM_MESON_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `separable_extension(QF,BF) (I:A->A)` ASSUME_TAC THENL
   [MATCH_MP_TAC SEPARABLE_EXTENSION_CHAR0 THEN
    ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:A->A`; `QF:A ring`; `BF:A ring`]
    PRIMITIVE_ELEMENT_THEOREM) THEN
  ASM_REWRITE_TAC[IMAGE_I] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `algebraic_over(QF,BF) (I:A->A) t` ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION; algebraic_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN `algebraic_over(QF,E) (I:A->A) t` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:A->A`; `I:A->A`; `QF:A ring`; `BF:A ring`; `E:A ring`;
      `t:A`] ALGEBRAIC_OVER_MONOMORPHIC_IMAGE) THEN
    REWRITE_TAC[I_O_ID; I_THM] THEN ANTS_TAC THENL
     [ASM_SMT_TAC[field_extension; ring_monomorphism];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `BF = subfield_generated (E:A ring) (t INSERT ring_carrier QF)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:A->A`; `QF:A ring`; `BF:A ring`; `t:A`]
      SUBFIELD_GENERATED_SIMPLE_ALGEBRAIC) THEN
    ASM_REWRITE_TAC[IMAGE_I] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC LAND_CONV [th]) THEN
    SUBGOAL_THEN `BF = subfield_generated (E:A ring) b`
     (fun th -> GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [th]) THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_IDEMPOT_GEN THEN
    ASM_REWRITE_TAC[INSERT_SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`E:A ring`; `QF:A ring`; `AF:A ring`; `t:A`]
    EXTENSION_DEGREE_SIMPLE_ANTIMONO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`I:A->A`; `QF:A ring`; `E:A ring`; `t:A`]
    SUBFIELD_GENERATED_SIMPLE_ALGEBRAIC) THEN
  MP_TAC(ISPECL [`I:A->A`; `AF:A ring`; `E:A ring`; `t:A`]
    SUBFIELD_GENERATED_SIMPLE_ALGEBRAIC) THEN
  ASM_REWRITE_TAC[IMAGE_I] THEN
  REPEAT(DISCH_THEN(SUBST_ALL_TAC o CONJUNCT1)) THEN
  SUBGOAL_THEN `subfield_generated (E:A ring) (a UNION b) =
                subfield_generated E (t INSERT ring_carrier AF)`
  SUBST1_TAC THENL
   [ALL_TAC;
    CONJ_TAC THENL [ALL_TAC; ASM_MESON_TAC[]] THEN
    MP_TAC(ISPECL [`I:A->A`; `AF:A ring`; `E:A ring`; `t:A`]
      SUBFIELD_GENERATED_SIMPLE_ALGEBRAIC) THEN
    ASM_REWRITE_TAC[IMAGE_I] THEN STRIP_TAC] THEN
  ONCE_REWRITE_TAC[GSYM SUBFIELD_GENERATED_UNION] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_SUBSET_EQ THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[UNION_SUBSET; INSERT_SUBSET] THEN
  SUBGOAL_THEN `ring_carrier AF SUBSET ring_carrier (E:A ring) /\
                ring_carrier BF SUBSET ring_carrier E /\
                ring_carrier QF SUBSET ring_carrier E`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> lhs(concl th) = `BF:A ring`))
  THEN REPEAT CONJ_TAC THEN
  TRY(MATCH_MP_TAC SUBFIELD_GENERATED_MONO THEN ASM SET_TAC[]) THEN
  REWRITE_TAC[SUBSET] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN
  ASM_REWRITE_TAC[UNION_SUBSET; INSERT_SUBSET; IN_UNION; IN_INSERT;
                  RING_CARRIER_SUBFIELD_GENERATED_SUBSET] THEN
  ASM SET_TAC[]);;

(* j(q^t) is an integral form ratio for G SUBSET Gamma0(t).                   *)

let QEXPAND_MODULAR_JQ_IN_INT_FORM_RATIOS_C = prove
 (`!(k:A ring) G t.
        field k /\ ~(t = 0) /\ G SUBSET congruence_subgroup_0 t
        ==> laurent_qexpand k t (modular_jq k) IN int_form_ratios_c k G`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
         [`k:A ring`; `group_carrier modular_group`; `G:mat2->bool`; `t:num`]
    QEXPAND_IMAGE_INT_FORM_RATIOS_C_SUBSET) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SUBSET_REFL; MODULAR_GROUP_TRANSLATION] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[SUBSET_TRANS; GAMMA0_SUBSET_SL2Z]; ALL_TAC] THEN
    REWRITE_TAC[FORALL_MAT2] THEN
    MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `ring_mat2 a b c d IN congruence_subgroup_0 t` MP_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2; int_divides] THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (X_CHOOSE_THEN `e:int` SUBST1_TAC)) THEN
    DISCH_TAC THEN EXISTS_TAC `(ring_mat2 a (&t * b) e d:mat2)` THEN
    REWRITE_TAC[RING_MAT2_COMPONENT; MODULAR_GROUP_CARRIER; IN_ELIM_THM;
                INTEGER_MATRIX_DET_MAT2] THEN
    POP_ASSUM MP_TAC THEN CONV_TAC INT_RING;
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[MODULAR_JQ_IN_INT_FORM_RATIOS_C; SUBSET_REFL]]);;

(* The q-expansion function field over C lies in the all-ratio field.         *)

let QEXP_FUNCTION_FIELD_C_SUBSET_FORM_RATIO_FIELD = prove
 (`!G. ring_carrier(qexp_function_field_c complex_ring G) SUBSET
       ring_carrier(subfield_generated (laurent_field complex_ring)
        (IMAGE (\c. laurent_embed complex_ring (poly_const complex_ring c))
               (:complex) UNION
         {x | ?k f g. modular_form k G f /\ modular_form k G g /\
                      ~(!n. qcoefficient (&1) g n = Cx(&0)) /\
                      x = ring_div (laurent_field complex_ring)
                       (laurent_embed complex_ring
                         (\m. qcoefficient (&1) f (m one)))
                       (laurent_embed complex_ring
                         (\m. qcoefficient (&1) g (m one)))}))`,
  GEN_TAC THEN REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_MONO THEN
  REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE; IN_UNION; IN_IMAGE;
              laurent_const; IN_UNIV; COMPLEX_RING_CLAUSES] THEN
  CONJ_TAC THENL [MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[INT_FORM_RATIOS_C; IN_ELIM_THM] THEN
  GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `w:num` (X_CHOOSE_THEN `f:complex->complex`
   (X_CHOOSE_THEN `g:complex->complex` (X_CHOOSE_THEN `pf:(1->num)->int`
   (X_CHOOSE_THEN `pg:(1->num)->int` STRIP_ASSUME_TAC))))) THEN
  DISJ2_TAC THEN
  MAP_EVERY EXISTS_TAC [`w:num`; `f:complex->complex`; `g:complex->complex`]
  THEN MAP_EVERY (fun (u,v) ->
    MP_TAC(ISPECL [u; v] QEXP_LAURENT_SERIES_INTEGRAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC)
   [`f:complex->complex`,`pf:(1->num)->int`;
    `g:complex->complex`,`pg:(1->num)->int`] THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `~(int_series_c complex_ring pg =
                 ring_0 (laurent_field complex_ring))` THEN
  MATCH_MP_TAC(TAUT `(q ==> p) ==> ~p ==> ~q`) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`g:complex->complex`; `pg:(1->num)->int`]
    QEXP_LAURENT_SERIES_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(MATCH_MP LRF_BASICS FIELD_COMPLEX_RING) THEN
  DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_0 o
    MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o CONJUNCT1 o
    CONJUNCT2 o CONJUNCT2) THEN
  MATCH_MP_TAC(MESON[]
   `(x:(1->num)->complex) = y
    ==> (f:((1->num)->complex)->((1->num)->complex)#((1->num)->complex)->bool)
        x =
        z ==> f y = z`) THEN
  REWRITE_TAC[FUN_EQ_THM; POWSER_RING; poly_0; poly_const; COND_ID;
              COMPLEX_RING_CLAUSES]);;

(* For Gamma1(N) the all-ratio field lies in the q-expansion function field  *)
(* (the case of Gamma_H(N) with H trivial).                                  *)

let FORM_RATIO_FIELD_GAMMA1_SUBSET_QEXP_FUNCTION_FIELD_C = prove
 (`!N. ~(N = 0)
       ==> ring_carrier(subfield_generated (laurent_field complex_ring)
            (IMAGE (\c. laurent_embed complex_ring
                          (poly_const complex_ring c)) (:complex) UNION
             {x | ?k f g. modular_form k (congruence_subgroup_1 N) f /\
                          modular_form k (congruence_subgroup_1 N) g /\
                          ~(!n. qcoefficient (&1) g n = Cx(&0)) /\
                          x = ring_div (laurent_field complex_ring)
                           (laurent_embed complex_ring
                             (\m. qcoefficient (&1) f (m one)))
                           (laurent_embed complex_ring
                             (\m. qcoefficient (&1) g (m one)))}))
           SUBSET
               ring_carrier(qexp_function_field_c complex_ring
                            (congruence_subgroup_1 N))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(rational_field,complex_ring) Cx`
  ASSUME_TAC THENL
   [REWRITE_TAC[ring_homomorphism; RATIONAL_FIELD_CLAUSES;
                COMPLEX_RING_CLAUSES; SUBSET; IN_UNIV;
                CX_NEG; CX_ADD; CX_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `field(laurent_field complex_ring)` ASSUME_TAC THENL
   [MESON_TAC[LAURENT_FIELD; FIELD_COMPLEX_RING]; ALL_TAC] THEN
  SUBGOAL_THEN `qexp_function_field_c complex_ring (congruence_subgroup_1 N) =
                laurent_base_change (rational_field,complex_ring) Cx
                  (xh_function_field N {&1})`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[xh_function_field; xh_function_field_c;
                 LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C;
                 FIELD_COMPLEX_RING] THEN
    AP_TERM_TAC THEN REWRITE_TAC[IN_SING; INT_OF_NUM_EQ] THEN
    REWRITE_TAC[SING_GSPEC; GAMMAH_TRIVIAL];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN CONJ_TAC THENL
   [ALL_TAC;
    ASM_SIMP_TAC[laurent_base_change; SUBFIELD_SUBFIELD_GENERATED]] THEN
  REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE; IN_UNIV] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `c:complex` THEN
    ASM_SIMP_TAC[xh_function_field; xh_function_field_c;
                 LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C;
                 FIELD_COMPLEX_RING] THEN
    REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
    REWRITE_TAC[IN_UNION; IN_IMAGE; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    REWRITE_TAC[GSYM laurent_const] THEN
    CONJ_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
    MP_TAC(ISPEC `complex_ring` LRF_EMBED) THEN
    REWRITE_TAC[FIELD_COMPLEX_RING; laurent_const] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[POWSER_RING; IN_ELIM_THM; SUBSET_UNIV; ring_powerseries;
      COMPLEX_RING_CLAUSES; IN_UNIV; INFINITE; FINITE_MONOMIAL_VARS_1];
    ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC
      `x:(((1->num)->complex)#((1->num)->complex))->bool` THEN
  DISCH_THEN(X_CHOOSE_THEN `w:num` (X_CHOOSE_THEN `f:complex->complex`
   (X_CHOOSE_THEN `g:complex->complex` STRIP_ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC QEXP_RATIO_IN_LAURENT_BASE_CHANGE_XH_FIELD THEN
  EXISTS_TAC `w:num` THEN
  ASM_REWRITE_TAC[IN_SING; INT_OF_NUM_EQ; SING_GSPEC; GAMMAH_TRIVIAL;
                  ZMOD_UNIT_SUBGROUP_TRIVIAL] THEN
  DISCH_TAC THEN UNDISCH_TAC `~(!n. qcoefficient (&1) g n = Cx(&0))` THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`&1:real`; `g:complex->complex`; `\z:complex. Cx(&0)`]
    QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE) THEN
  ASM_SIMP_TAC[QCOEFF_CONST; REAL_LT_01; COND_ID]);;

(* Degrees of intermediate subfields are bounded by the total degree.         *)

let EXTENSION_DEGREE_SUBFIELD_LE = prove
 (`!(l:A ring) s t u.
     field l /\
     ring_carrier(subfield_generated l s) SUBSET
     ring_carrier(subfield_generated l t) /\
     ring_carrier(subfield_generated l t) SUBSET
     ring_carrier(subfield_generated l u) /\
     finite_extension(subfield_generated l s,subfield_generated l u) I
     ==> finite_extension(subfield_generated l s,subfield_generated l t) I /\
         finite_extension(subfield_generated l t,subfield_generated l u) I /\
         extension_degree(subfield_generated l s,subfield_generated l t) I <=
         extension_degree(subfield_generated l s,subfield_generated l u) I /\
         extension_degree(subfield_generated l t,subfield_generated l u) I <=
         extension_degree(subfield_generated l s,subfield_generated l u) I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field_extension(subfield_generated l s,subfield_generated l t) (I:A->A) /\
    field_extension(subfield_generated l t,subfield_generated l u) (I:A->A)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED_SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`I:A->A`; `I:A->A`; `subfield_generated (l:A ring) s`;
    `subfield_generated (l:A ring) t`; `subfield_generated (l:A ring) u`]
    FINITE_EXTENSION_TRANS_EQ) THEN
  ASM_REWRITE_TAC[I_O_ID] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`l:A ring`; `s:A->bool`; `t:A->bool`; `u:A->bool`]
    EXTENSION_DEGREE_SUBFIELD_TOWER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (l:A ring) s`;
    `subfield_generated (l:A ring) t`] EXTENSION_DEGREE_EQ_0) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (l:A ring) t`;
    `subfield_generated (l:A ring) u`] EXTENSION_DEGREE_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN CONJ_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `n = n * 1`] THEN
    REWRITE_TAC[LE_MULT_LCANCEL] THEN ASM_ARITH_TAC;
    GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `n = 1 * n`] THEN
    REWRITE_TAC[LE_MULT_RCANCEL] THEN ASM_ARITH_TAC]);;

(* The degree of FF(Gamma1 M INTER Gamma0(Ml')) over FF(Gamma1 M) is at most  *)
(* the index.                                                                 *)

let QEXP_FUNCTION_FIELD_C_GAMMA1_DEGREE_LE_INDEX =
  let aat = `\G:mat2->bool. subfield_generated (laurent_field complex_ring)
     (IMAGE (\c. laurent_embed complex_ring (poly_const complex_ring c))
            (:complex) UNION
      {x | ?k f g. modular_form k G f /\ modular_form k G g /\
                   ~(!n. qcoefficient (&1) g n = Cx(&0)) /\
                   x = ring_div (laurent_field complex_ring)
                    (laurent_embed complex_ring
                     (\m. qcoefficient (&1) f (m one)))
                    (laurent_embed complex_ring
                      (\m. qcoefficient (&1) g (m one)))})` in
  let aa g = rand(concl(BETA_CONV(mk_comb(aat,g)))) in
  let g1 = `congruence_subgroup_1 M` and gb = `congruence_subgroup_1 M INTER
      congruence_subgroup_0 (M * l')` in
  prove
 (`!M l'. ~(M = 0) /\ ~(l' = 0)
     ==>
     finite_extension(qexp_function_field_c complex_ring
                      (congruence_subgroup_1 M),
           qexp_function_field_c complex_ring
             (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * l'))) I
                 /\
         extension_degree(qexp_function_field_c complex_ring
                          (congruence_subgroup_1 M),
           qexp_function_field_c complex_ring
             (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * l'))) I
                 <=
         CARD (IMAGE (right_coset modular_group
                       (congruence_subgroup_1 M INTER
                        congruence_subgroup_0 (M * l')))
                            (congruence_subgroup_1 M))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(laurent_field complex_ring)` ASSUME_TAC THENL
   [MESON_TAC[LAURENT_FIELD; FIELD_COMPLEX_RING]; ALL_TAC] THEN
  MP_TAC(ISPECL [g1; gb; mk_icomb(`ring_carrier:(A)ring->A->bool`, aa g1);
                 mk_icomb(`ring_carrier:(A)ring->A->bool`, aa gb)]
    RELRANK_ADJOIN_QEXPANSION_DIV_LE_REL_INDEX) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
             SUBGROUP_OF_CONGRUENCE_SUBGROUP_0; SUBGROUP_OF_INTER;
             INTER_SUBSET; IN_INTER; CONGRUENCE_SUBGROUP_1_TRANSLATION;
             CONGRUENCE_SUBGROUP_0_TRANSLATION]
    THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC (mk_comb(`group_cosets modular_group`, gb)) THEN CONJ_TAC THENL
     [MATCH_MP_TAC SL2Z_COSETS_FINITE_SUPERGROUP THEN
      EXISTS_TAC `congruence_subgroup_1 (M * l')` THEN
      ASM_SIMP_TAC[FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1; MULT_EQ_0;
                   SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
                   SUBGROUP_OF_CONGRUENCE_SUBGROUP_0; SUBGROUP_OF_INTER] THEN
      REWRITE_TAC[SUBSET; FORALL_MAT2; IN_INTER; IN_GAMMA1;
                  IN_CONGRUENCE_SUBGROUP_0_MAT2;
                  GSYM INT_OF_NUM_MUL] THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN INTEGER_TAC;
      REWRITE_TAC[group_cosets; SUBSET; IN_ELIM_THM] THEN
      MESON_TAC[GAMMA1_SUBSET_SL2Z; SUBSET]];
    ALL_TAC] THEN
  SUBGOAL_THEN
  (mk_eq(aa g1, `qexp_function_field_c complex_ring
         (congruence_subgroup_1 M)`))
  ASSUME_TAC THENL
   [REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
    ONCE_REWRITE_TAC[GSYM SUBRING_GENERATED_BY_SUBFIELD_GENERATED] THEN
    AP_TERM_TAC THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [REWRITE_TAC[GSYM QEXP_FUNCTION_FIELD_C] THEN
      ASM_SIMP_TAC[FORM_RATIO_FIELD_GAMMA1_SUBSET_QEXP_FUNCTION_FIELD_C];
      REWRITE_TAC[GSYM QEXP_FUNCTION_FIELD_C;
                  QEXP_FUNCTION_FIELD_C_SUBSET_FORM_RATIO_FIELD]];
    ALL_TAC] THEN
  SUBGOAL_THEN (mk_icomb(mk_icomb(`(SUBSET):(A->bool)->(A->bool)->bool`,
     mk_icomb(`ring_carrier:(A)ring->A->bool`, aa g1)),
     mk_icomb(`ring_carrier:(A)ring->A->bool`, aa gb)))
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBFIELD_GENERATED_MONO THEN
    REWRITE_TAC[SUBSET; IN_UNION; IN_ELIM_THM] THEN
    MESON_TAC[MODULAR_FORM_ALT; MODULAR_FORM_MULT_SUBSET; INTER_SUBSET];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SET_RULE `!s t:A->bool. s SUBSET t ==> s INTER t = s`;
               SUBRING_GENERATED_BY_SUBFIELD_GENERATED] THEN
  REWRITE_TAC[SIMPLE_IMAGE] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[QEXP_FUNCTION_FIELD_C; ETA_AX]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBRING_GENERATED_BY_SUBFIELD_GENERATED]) THEN
  REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
  MP_TAC(ISPECL [`laurent_field complex_ring`;
    `IMAGE (laurent_const complex_ring) (ring_carrier complex_ring) UNION
     int_form_ratios_c complex_ring (congruence_subgroup_1 M)`;
    `IMAGE (laurent_const complex_ring) (ring_carrier complex_ring) UNION
     int_form_ratios_c complex_ring
         (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * l'))`;
    rand(aa gb)] EXTENSION_DEGREE_SUBFIELD_LE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC;
           ACCEPT_TAC(REWRITE_RULE[QEXP_FUNCTION_FIELD_C]
             (SPEC `congruence_subgroup_1 M INTER
              congruence_subgroup_0 (M * l')`
               QEXP_FUNCTION_FIELD_C_SUBSET_FORM_RATIO_FIELD));
           MATCH_MP_TAC SUBFIELD_GENERATED_MONO THEN
           MP_TAC(ISPECL [`complex_ring`; `congruence_subgroup_1 M`;
             `congruence_subgroup_1 M INTER congruence_subgroup_0 (M * l')`]
             INT_FORM_RATIOS_C_MONO) THEN
           REWRITE_TAC[INTER_SUBSET] THEN SET_TAC[]];
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LE_TRANS]]);;

(* The entrywise condition for Gamma1 M and Gamma1 M INTER Gamma0(Mm).        *)

let GAMMA1_INTER_GAMMA0_STRETCH = prove
 (`!M m A. ~(m = 0) /\
  A IN congruence_subgroup_1 M INTER congruence_subgroup_0 (M * m)
           ==> ?B. B IN congruence_subgroup_1 M /\ B$1$1 = A$1$1 /\
                   B$1$2 = &m * A$1$2 /\ &m * B$2$1 = A$2$1 /\
                   B$2$2 = A$2$2`,
  REPEAT GEN_TAC THEN SPEC_TAC(`A:mat2`,`A:mat2`) THEN
  REWRITE_TAC[FORALL_MAT2; IN_INTER; IN_GAMMA1; IN_CONGRUENCE_SUBGROUP_0_MAT2]
  THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  STRIP_TAC THEN UNDISCH_TAC `&(M * m) divides (c:int)` THEN
  REWRITE_TAC[int_divides; GSYM INT_OF_NUM_MUL] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:int` SUBST_ALL_TAC) THEN
  EXISTS_TAC `(ring_mat2 a (&m * b) (&M * e) d:mat2)` THEN
  REWRITE_TAC[IN_GAMMA1; RING_MAT2_COMPONENT] THEN
  REPEAT CONJ_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th -> not(is_neg(concl th))))) THEN
  POP_ASSUM_LIST(K ALL_TAC) THEN INTEGER_TAC);;

(* The q-expansion map along m sends FF(G) into FF(G') under that condition.  *)

let QEXP_FUNCTION_FIELD_C_QEXPAND_SUBSET = prove
 (`!(k:A ring) G G' m.
     field k /\ G SUBSET group_carrier modular_group /\
         G' SUBSET group_carrier modular_group /\
             ring_mat2 (&1) (&1) (&0) (&1) IN G /\
     ~(m = 0) /\
     (!A. A IN G'
          ==> ?B. B IN G /\ B$1$1 = A$1$1 /\
                  B$1$2 = &m * A$1$2 /\ &m * B$2$1 = A$2$1 /\
                  B$2$2 = A$2$2)
     ==> IMAGE (laurent_qexpand k m) (ring_carrier(qexp_function_field_c k G))
         SUBSET ring_carrier(qexp_function_field_c k G')`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_monomorphism(laurent_field k,laurent_field k)
      (laurent_qexpand (k:A ring) m)` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_homomorphism(laurent_field k,laurent_field k)
        (laurent_qexpand (k:A ring) m)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND]; ALL_TAC] THEN
    MP_TAC(ISPECL [`laurent_field (k:A ring)`; `laurent_field (k:A ring)`;
                   `laurent_qexpand (k:A ring) m`]
      FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
    ASM_SIMP_TAC[LAURENT_FIELD] THEN
    MATCH_MP_TAC(TAUT `~p ==> p \/ q ==> q`) THEN
    DISCH_THEN(MP_TAC o SPEC `ring_1(laurent_field (k:A ring))`) THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
    ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL; LAURENT_FIELD];
    ALL_TAC] THEN
  REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
  ONCE_REWRITE_TAC[SUBFIELD_GENERATED_RESTRICT] THEN
  MP_TAC(ISPECL
   [`laurent_field (k:A ring)`; `laurent_field (k:A ring)`;
    `laurent_qexpand (k:A ring) m`;
    `ring_carrier(laurent_field k) INTER
     (IMAGE (laurent_const k) (ring_carrier k) UNION
      int_form_ratios_c (k:A ring) G)`]
   SUBFIELD_GENERATED_BY_MONOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[INTER_SUBSET] THEN
    ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; LAURENT_FIELD];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_MONO THEN
  MP_TAC(ISPECL [`k:A ring`; `G:mat2->bool`; `G':mat2->bool`; `m:num`]
    QEXPAND_IMAGE_INT_FORM_RATIOS_C_SUBSET) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_INTER; IN_UNION] THEN
  DISCH_TAC THEN X_GEN_TAC `x:((1->num)->A)#((1->num)->A)->bool` THEN
  REWRITE_TAC[IN_IMAGE] THEN STRIP_TAC THEN
  (CONJ_TAC THENL
    [FIRST_X_ASSUM(MP_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
     REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
     ASM_SIMP_TAC[];
     ASM_SIMP_TAC[LAURENT_QEXPAND_CONST] THEN ASM SET_TAC[]]));;

(* Base change of the field adjoined by q-expanded elements.                  *)

let LAURENT_BASE_CHANGE_QEXPAND_ADJOIN = prove
 (`!(k:A ring) (k':B ring) (h:A->B) n f0.
     field k /\ field k' /\ ring_homomorphism(k,k') h /\ ~(n = 0) /\
     ring_carrier f0 SUBSET ring_carrier(laurent_field k)
     ==> laurent_base_change (k,k') h
          (subfield_generated (laurent_field k)
            (IMAGE (laurent_const k) (ring_carrier k) UNION
             IMAGE (laurent_qexpand k n) (ring_carrier f0))) =
         subfield_generated (laurent_field k')
          (IMAGE (laurent_const k') (ring_carrier k') UNION
           IMAGE (laurent_qexpand k' n)
            (ring_carrier(laurent_base_change (k,k') h f0)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(laurent_field k,laurent_field k)
      (laurent_qexpand (k:A ring) n) /\
    ring_homomorphism(laurent_field k',laurent_field k')
      (laurent_qexpand (k':B ring) n) /\
    ring_homomorphism(laurent_field k,laurent_field k')
      (laurent_coeffmap (k:A ring,k':B ring) h)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND;
                 RING_HOMOMORPHISM_LAURENT_COEFFMAP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_monomorphism(laurent_field k',laurent_field k')
      (laurent_qexpand (k':B ring) n)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`laurent_field (k':B ring)`; `laurent_field (k':B ring)`;
                   `laurent_qexpand (k':B ring) n`]
      FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
    ASM_SIMP_TAC[LAURENT_FIELD] THEN
    MATCH_MP_TAC(TAUT `~p ==> p \/ q ==> q`) THEN
    DISCH_THEN(MP_TAC o SPEC `ring_1(laurent_field (k':B ring))`) THEN
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 (ASSUME
     `ring_homomorphism(laurent_field k',laurent_field k')
        (laurent_qexpand (k':B ring) n)`)] THEN
    ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL; LAURENT_FIELD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `k':B ring`; `h:A->B`;
    `IMAGE (laurent_const k) (ring_carrier k) UNION
     IMAGE (laurent_qexpand k n) (ring_carrier
         (f0:(((1->num)->A)#((1->num)->A)->bool)ring))`]
    LAURENT_BASE_CHANGE_SUBFIELD_GENERATED) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[LAURENT_CONST] THEN
    UNDISCH_TAC `ring_homomorphism(laurent_field k,laurent_field k)
      (laurent_qexpand (k:A ring) n)` THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM SET_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[laurent_base_change] THEN
  MP_TAC(ISPECL [`laurent_field (k':B ring)`; `laurent_field (k':B ring)`;
    `laurent_qexpand (k':B ring) n`;
    `IMAGE (laurent_const k') (ring_carrier k') UNION
     IMAGE (laurent_coeffmap (k:A ring,k':B ring) h) (ring_carrier f0)`]
    SUBFIELD_GENERATED_BY_MONOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; LAURENT_FIELD] THEN
    ASM_REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[LAURENT_CONST] THEN
    UNDISCH_TAC `ring_homomorphism(laurent_field k,laurent_field k')
      (laurent_coeffmap (k:A ring,k':B ring) h)` THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM SET_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  REWRITE_TAC[SUBFIELD_GENERATED_UNION_RIGHT] THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `(!c. c IN ring_carrier k
         ==> laurent_coeffmap (k,k') h (laurent_const k c) =
             laurent_const k' ((h:A->B) c) /\ h c IN ring_carrier k') /\
    (!c. c IN ring_carrier k'
         ==> laurent_qexpand k' n (laurent_const k' c) = laurent_const k' c) /\
    (!y. y IN ring_carrier f0
         ==> laurent_coeffmap (k,k') h (laurent_qexpand k n y) =
             laurent_qexpand k' n (laurent_coeffmap (k,k') h y))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[LAURENT_COEFFMAP_CONST] THEN
      UNDISCH_TAC `ring_homomorphism(k,k') (h:A->B)` THEN
      REWRITE_TAC[ring_homomorphism] THEN ASM SET_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[LAURENT_QEXPAND_CONST]; ALL_TAC] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC LAURENT_COEFFMAP_QEXPAND THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IMAGE_UNION; GSYM IMAGE_o; o_DEF] THEN
  REWRITE_TAC[EXTENSION; IN_UNION; IN_IMAGE] THEN ASM SMT_TAC[]);;

(* Base change of a compositum.                                               *)

let LAURENT_BASE_CHANGE_SUP = prove
 (`!(k:A ring) (k':B ring) (h:A->B) a b.
     field k /\ field k' /\ ring_homomorphism(k,k') h /\
     a SUBSET ring_carrier(laurent_field k) /\
     b SUBSET ring_carrier(laurent_field k)
     ==> laurent_base_change (k,k') h
          (subfield_generated (laurent_field k)
            (ring_carrier(subfield_generated (laurent_field k) a) UNION
             ring_carrier(subfield_generated (laurent_field k) b))) =
         subfield_generated (laurent_field k')
          (ring_carrier(laurent_base_change (k,k') h
                         (subfield_generated (laurent_field k) a)) UNION
           ring_carrier(laurent_base_change (k,k') h
                         (subfield_generated (laurent_field k) b)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SUBFIELD_GENERATED_UNION] THEN
  ASM_SIMP_TAC[LAURENT_BASE_CHANGE_SUBFIELD_GENERATED; UNION_SUBSET] THEN
  REWRITE_TAC[SUBFIELD_GENERATED_UNION; IMAGE_UNION] THEN
  AP_TERM_TAC THEN SET_TAC[]);;

(* Integral form ratios are Laurent series.                                   *)

let INT_FORM_RATIOS_C_SUBSET_LAURENT = prove
 (`!(k:A ring) G.
     field k ==> int_form_ratios_c k G SUBSET ring_carrier(laurent_field k)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[INT_FORM_RATIOS_C; SUBSET; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_DIV THEN
  ASM_SIMP_TAC[INT_SERIES_C_IN_CARRIER]);;

(* The q-expansion map preserves relative degrees of subfields containing the *)
(* constants.                                                                 *)

let QEXPAND_ADJOIN_EXTENSION_DEGREE =
  (* local copy of EXTENSION_DEGREE_EMBEDDED_SUBFIELDS, *)
  (* FLT/brauer_reciprocity.ml *)
  let EXTENSION_DEGREE_EMBEDDED_SUBFIELDS =
  prove
   (`!(f:A->B) (ph:B->C) k l c s t.
       field_extension(k,l) f /\ field_extension(l,c) ph /\
       IMAGE ph (ring_carrier l) = ring_carrier(subfield_generated c t) /\
       IMAGE (ph o f) (ring_carrier k) = ring_carrier(subfield_generated c s)
       ==> extension_degree(subfield_generated c s,subfield_generated c t) I =
           extension_degree(k,l) f`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `field_extension(l,subfield_generated c (t:C->bool)) (ph:B->C)`
      ASSUME_TAC THENL
     [ONCE_REWRITE_TAC[GSYM SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED] THEN
      MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED THEN
      ASM_REWRITE_TAC[SUBSET_REFL];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`I:C->C`; `(ph:B->C) o (f:A->B)`;
                   `subfield_generated c (s:C->bool)`; `k:A ring`;
                   `subfield_generated c (t:C->bool)`]
                     EXTENSION_DEGREE_EQ_IMAGE) THEN
    ASM_REWRITE_TAC[IMAGE_I] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`f:A->B`; `ph:B->C`; `k:A ring`; `l:B ring`;
                   `subfield_generated c (t:C->bool)`]
      EXTENSION_DEGREE_TOWER_LAW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`ph:B->C`; `l:B ring`; `subfield_generated c (t:C->bool)`]
           EXTENSION_DEGREE_EQ_1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        REWRITE_TAC[MULT_CLAUSES]) in
  prove
 (`!(k:A ring) m s t.
     field k /\ ~(m = 0) /\
     s SUBSET ring_carrier(laurent_field k) /\
     t SUBSET ring_carrier(laurent_field k) /\
     IMAGE (laurent_const k) (ring_carrier k) SUBSET s /\
     ring_carrier(subfield_generated (laurent_field k) s) SUBSET
     ring_carrier(subfield_generated (laurent_field k) t)
     ==> extension_degree
          (subfield_generated (laurent_field k)
            (IMAGE (laurent_const k) (ring_carrier k) UNION
             IMAGE (laurent_qexpand k m)
              (ring_carrier(subfield_generated (laurent_field k) s))),
           subfield_generated (laurent_field k)
            (IMAGE (laurent_const k) (ring_carrier k) UNION
             IMAGE (laurent_qexpand k m)
              (ring_carrier(subfield_generated (laurent_field k) t)))) I =
         extension_degree(subfield_generated (laurent_field k) s,
                          subfield_generated (laurent_field k) t) I`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(laurent_field k,laurent_field k)
      (laurent_qexpand (k:A ring) m)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_monomorphism(laurent_field k,laurent_field k)
      (laurent_qexpand (k:A ring) m)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`laurent_field (k:A ring)`; `laurent_field (k:A ring)`;
                   `laurent_qexpand (k:A ring) m`]
      FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
    ASM_SIMP_TAC[LAURENT_FIELD] THEN
    MATCH_MP_TAC(TAUT `~p ==> p \/ q ==> q`) THEN
    DISCH_THEN(MP_TAC o SPEC `ring_1(laurent_field (k:A ring))`) THEN
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 (ASSUME
     `ring_homomorphism(laurent_field k,laurent_field k)
        (laurent_qexpand (k:A ring) m)`)] THEN
    ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL; LAURENT_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x SUBSET ring_carrier(laurent_field k)
        ==> IMAGE (laurent_qexpand k m)
             (ring_carrier(subfield_generated (laurent_field k) x)) =
            ring_carrier(subfield_generated (laurent_field (k:A ring))
             (IMAGE (laurent_qexpand k m) x))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_BY_MONOMORPHIC_IMAGE THEN
    ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; LAURENT_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (laurent_const k) (ring_carrier k) UNION
    IMAGE (laurent_qexpand k m)
     (ring_carrier(subfield_generated (laurent_field (k:A ring)) s)) =
    IMAGE (laurent_qexpand k m)
     (ring_carrier(subfield_generated (laurent_field (k:A ring)) s)) /\
    IMAGE (laurent_const k) (ring_carrier k) UNION
    IMAGE (laurent_qexpand k m)
     (ring_carrier(subfield_generated (laurent_field (k:A ring)) t)) =
    IMAGE (laurent_qexpand k m)
     (ring_carrier(subfield_generated (laurent_field (k:A ring)) t))`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[SET_RULE `(a:Z->bool) UNION b = b <=> a SUBSET b`] THEN
    SUBGOAL_THEN
     `IMAGE (laurent_const k) (ring_carrier k) SUBSET
      ring_carrier(subfield_generated (laurent_field (k:A ring)) s)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC SUBSET_TRANS THEN
      EXISTS_TAC `s:(((1->num)->A)#((1->num)->A)->bool)->bool` THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`laurent_field (k:A ring)`;
                     `s:(((1->num)->A)#((1->num)->A)->bool)->bool`]
        SUBFIELD_GENERATED_SUBSET_CARRIER) THEN
      ASM SET_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_IMAGE] THEN
    CONJ_TAC THEN X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    EXISTS_TAC `laurent_const k (c:A)` THEN
    ASM_SIMP_TAC[LAURENT_QEXPAND_CONST] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC EXTENSION_DEGREE_EMBEDDED_SUBFIELDS THEN
  EXISTS_TAC `laurent_qexpand (k:A ring) m` THEN
  ASM_SIMP_TAC[IMAGE_o; IMAGE_I; SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED] THEN
  ASM_SIMP_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED_SUBSET; LAURENT_FIELD] THEN
  REWRITE_TAC[field_extension] THEN
  ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; LAURENT_FIELD] THEN
  UNDISCH_TAC `ring_monomorphism(laurent_field k,laurent_field k)
      (laurent_qexpand (k:A ring) m)` THEN
  REWRITE_TAC[ring_monomorphism] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_FROM_SUBFIELD_GENERATED] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_MESON_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET]);;

(* j(q^(m M m')) lies in the field adjoined by the q-expansions of FF(Gamma1  *)
(* M INTER Gamma0(Mm')).                                                      *)

let QEXPAND_MODULAR_JQ_IN_QEXPAND_ADJOIN = prove
 (`!(k:A ring) M m m'.
     field k /\ ~(M = 0) /\ ~(m = 0) /\ ~(m' = 0)
     ==> laurent_qexpand k (m * (M * m')) (modular_jq k) IN
         ring_carrier(subfield_generated (laurent_field k)
          (IMAGE (laurent_const k) (ring_carrier k) UNION
           IMAGE (laurent_qexpand k m)
            (ring_carrier(qexp_function_field_c k
              (congruence_subgroup_1 M INTER
               congruence_subgroup_0 (M * m'))))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `laurent_qexpand k (M * m') (modular_jq k) IN
    ring_carrier(qexp_function_field_c (k:A ring)
     (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * m')))`
  ASSUME_TAC THENL
   [REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN
    ASM_SIMP_TAC[UNION_SUBSET; INT_FORM_RATIOS_C_SUBSET_LAURENT; IN_UNION] THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; LAURENT_CONST]; DISJ2_TAC] THEN
    MATCH_MP_TAC QEXPAND_MODULAR_JQ_IN_INT_FORM_RATIOS_C THEN
    ASM_REWRITE_TAC[MULT_EQ_0; INTER_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_qexpand k (m * (M * m')) (modular_jq k) =
    laurent_qexpand (k:A ring) m (laurent_qexpand k (M * m') (modular_jq k))`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC LAURENT_QEXPAND_QEXPAND THEN
    ASM_REWRITE_TAC[MULT_EQ_0] THEN
    MP_TAC(ISPECL [`k:A ring`; `group_carrier modular_group`]
           MODULAR_JQ_IN_INT_FORM_RATIOS_C) THEN
    MP_TAC(ISPECL [`k:A ring`; `group_carrier modular_group`]
           INT_FORM_RATIOS_C_SUBSET_LAURENT) THEN
    ASM_REWRITE_TAC[SUBSET_REFL] THEN SET_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN
  REWRITE_TAC[UNION_SUBSET; IN_UNION] THEN
  CONJ_TAC THENL [ALL_TAC; DISJ2_TAC THEN ASM SET_TAC[]] THEN
  ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; LAURENT_CONST] THEN
  X_GEN_TAC `y:((1->num)->A)#((1->num)->A)->bool` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:num`] RING_HOMOMORPHISM_LAURENT_QEXPAND) THEN
  ASM_REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
  ASM_MESON_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET;
                QEXP_FUNCTION_FIELD_C]);;

(* The index of Gamma0(N) INTER G in G is at most the degree of any finite    *)
(* extension of FF(G) containing j(q^N).                                      *)

let REL_INDEX_GAMMA0_LE_EXTENSION_DEGREE_C = prove
 (`!G N u.
     G subgroup_of modular_group /\ ring_mat2 (&1) (&1) (&0) (&1) IN G /\
         ~(N = 0) /\
     u SUBSET ring_carrier(laurent_field complex_ring) /\
     ring_carrier(qexp_function_field_c complex_ring G) SUBSET
     ring_carrier(subfield_generated (laurent_field complex_ring) u) /\
     laurent_qexpand complex_ring N (modular_jq complex_ring) IN
     ring_carrier(subfield_generated (laurent_field complex_ring) u) /\
     finite_extension(qexp_function_field_c complex_ring G,
                      subfield_generated (laurent_field complex_ring) u) I
     ==>
     CARD(IMAGE
          (\A. right_coset modular_group (congruence_subgroup_0 N INTER G) A)
              G)
              <=
         extension_degree(qexp_function_field_c complex_ring G,
                          subfield_generated (laurent_field complex_ring) u)
                         I`,
  REPEAT GEN_TAC THEN REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
  ABBREV_TAC
   `sG = IMAGE (laurent_const complex_ring) (ring_carrier complex_ring) UNION
         int_form_ratios_c complex_ring G` THEN
  ABBREV_TAC
   `ag = IMAGE (\c. laurent_embed complex_ring (poly_const complex_ring c))
          (:complex) UNION
         {x | ?k f g. modular_form k G f /\ modular_form k G g /\
                      ~(!n. qcoefficient (&1) g n = Cx(&0)) /\
                      x = ring_div (laurent_field complex_ring)
                       (laurent_embed complex_ring
                        (\m. qcoefficient (&1) f (m one)))
                       (laurent_embed complex_ring
                         (\m. qcoefficient (&1) g (m one)))}` THEN
  ABBREV_TAC `th = laurent_qexpand complex_ring N (modular_jq complex_ring)`
      THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `field(laurent_field complex_ring)` ASSUME_TAC THENL
   [MESON_TAC[LAURENT_FIELD; FIELD_COMPLEX_RING]; ALL_TAC] THEN
  SUBGOAL_THEN `sG SUBSET ring_carrier(laurent_field complex_ring)`
  ASSUME_TAC THENL
   [EXPAND_TAC "sG" THEN
    SIMP_TAC[UNION_SUBSET; INT_FORM_RATIOS_C_SUBSET_LAURENT;
             FIELD_COMPLEX_RING] THEN
    SIMP_TAC[SUBSET; FORALL_IN_IMAGE; LAURENT_CONST; FIELD_COMPLEX_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated (laurent_field complex_ring) sG) SUBSET
    ring_carrier(subfield_generated (laurent_field complex_ring) ag)`
  ASSUME_TAC THENL
   [MP_TAC(SPEC `G:mat2->bool` QEXP_FUNCTION_FIELD_C_SUBSET_FORM_RATIO_FIELD)
       THEN
    ASM_REWRITE_TAC[QEXP_FUNCTION_FIELD_C];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension(subfield_generated (laurent_field complex_ring) sG,
                    laurent_field complex_ring) I /\
    field_extension(subfield_generated (laurent_field complex_ring) ag,
                    laurent_field complex_ring) I /\
    field_extension(subfield_generated (laurent_field complex_ring) u,
                    laurent_field complex_ring) I /\
    field_extension(subfield_generated (laurent_field complex_ring) sG,
                    subfield_generated (laurent_field complex_ring) u) I`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED;
                 FIELD_EXTENSION_SUBFIELD_GENERATED_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `algebraic_over(subfield_generated (laurent_field complex_ring) sG,
                   laurent_field complex_ring) I th`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`I:(((1->num)->complex)#((1->num)->complex)->bool)->
         (((1->num)->complex)#((1->num)->complex)->bool)`;
      `I:(((1->num)->complex)#((1->num)->complex)->bool)->
         (((1->num)->complex)#((1->num)->complex)->bool)`;
      `subfield_generated (laurent_field complex_ring) sG`;
      `subfield_generated (laurent_field complex_ring) u`;
      `laurent_field complex_ring`;
      `th:((1->num)->complex)#((1->num)->complex)->bool`]
     ALGEBRAIC_OVER_MONOMORPHIC_IMAGE) THEN
    REWRITE_TAC[I_O_ID; I_THM] THEN ANTS_TAC THENL
     [ASM_SMT_TAC[field_extension; ring_monomorphism]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP FINITE_IMP_ALGEBRAIC_EXTENSION) THEN
    REWRITE_TAC[algebraic_extension] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`laurent_field complex_ring`;
    `subfield_generated (laurent_field complex_ring) sG`;
    `subfield_generated (laurent_field complex_ring) ag`;
    `th:((1->num)->complex)#((1->num)->complex)->bool`]
   EXTENSION_DEGREE_SIMPLE_ANTIMONO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`I:(((1->num)->complex)#((1->num)->complex)->bool)->
       (((1->num)->complex)#((1->num)->complex)->bool)`;
    `subfield_generated (laurent_field complex_ring) sG`;
    `laurent_field complex_ring`;
    `th:((1->num)->complex)#((1->num)->complex)->bool`]
   SUBFIELD_GENERATED_SIMPLE_ALGEBRAIC) THEN
  MP_TAC(ISPECL
   [`I:(((1->num)->complex)#((1->num)->complex)->bool)->
       (((1->num)->complex)#((1->num)->complex)->bool)`;
    `subfield_generated (laurent_field complex_ring) ag`;
    `laurent_field complex_ring`;
    `th:((1->num)->complex)#((1->num)->complex)->bool`]
   SUBFIELD_GENERATED_SIMPLE_ALGEBRAIC) THEN
  ASM_REWRITE_TAC[IMAGE_I] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  SUBGOAL_THEN
   `subfield_generated (laurent_field complex_ring)
     (th INSERT ring_carrier
       (subfield_generated (laurent_field complex_ring) ag)) =
    subfield_generated (laurent_field complex_ring) (th INSERT ag)`
  ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[SET_RULE
     `(x:(((1->num)->complex)#((1->num)->complex)->bool)) INSERT s =
      {x} UNION s`] THEN
    REWRITE_TAC[SUBFIELD_GENERATED_UNION_RIGHT];
    ALL_TAC] THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  MP_TAC(ISPECL [`G:mat2->bool`; `N:num`;
    `subfield_generated (laurent_field complex_ring) ag`;
    `subfield_generated (laurent_field complex_ring) (th INSERT ag)`]
    REL_INDEX_GAMMA0_LE_RELRANK_ADJOIN_INSERT_JQ_NMOD_C) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC LE_TRANS THEN
  EXISTS_TAC
   `extension_degree(subfield_generated (laurent_field complex_ring) ag,
     subfield_generated (laurent_field complex_ring) (th INSERT ag)) I` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LE_TRANS THEN
  EXISTS_TAC
   `extension_degree
     (subfield_generated (laurent_field complex_ring) sG,
      subfield_generated (laurent_field complex_ring)
       (th INSERT ring_carrier
         (subfield_generated (laurent_field complex_ring) sG))) I` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`laurent_field complex_ring`;
      `sG:(((1->num)->complex)#((1->num)->complex)->bool)->bool`;
    `th INSERT ring_carrier
       (subfield_generated (laurent_field complex_ring) sG)`;
    `u:(((1->num)->complex)#((1->num)->complex)->bool)->bool`]
   EXTENSION_DEGREE_SUBFIELD_LE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`laurent_field complex_ring`;
        `th INSERT ring_carrier
           (subfield_generated (laurent_field complex_ring) sG)`]
        SUBFIELD_GENERATED_SUBSET_CARRIER) THEN
      MP_TAC(ISPECL [`laurent_field complex_ring`;
          `sG:(((1->num)->complex)#((1->num)->complex)->bool)->bool`]
        RING_CARRIER_SUBFIELD_GENERATED_SUBSET) THEN
      SET_TAC[];
      MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
      ASM_REWRITE_TAC[INSERT_SUBSET; SUBFIELD_SUBFIELD_GENERATED_EQ] THEN
      ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED]];
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[]]);;

(* Over C: the degree of the roof over QQ is the product.                    *)

let X1_HECKE_COMPOSITUM_DEGREE_MUL_C =
  (* local copy of RING_CHAR_LAURENT_FIELD, FLT/modcurve_tateorigin.ml *)
  let RING_CHAR_LAURENT_FIELD =
  prove
   (`!k:A ring. field k ==> ring_char(laurent_field k) = ring_char k`,
    REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC RING_CHAR_MONOMORPHIC_IMAGE THEN
    EXISTS_TAC `laurent_const (k:A ring)` THEN
    MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[LAURENT_CONST] THEN
    ASM_MESON_TAC[LAURENT_FIELD; field; TRIVIAL_RING_10]) in
  prove
 (`!M m m'.
     ~(M = 0) /\ ~(m = 0) /\ ~(m' = 0) /\ coprime(m,m')
     ==> extension_degree
          (subfield_generated (laurent_field complex_ring)
            (IMAGE (laurent_const complex_ring) (ring_carrier complex_ring)
             UNION IMAGE (laurent_qexpand complex_ring m)
              (ring_carrier(qexp_function_field_c complex_ring
                            (congruence_subgroup_1 M)))),
           subfield_generated (laurent_field complex_ring)
            (ring_carrier(qexp_function_field_c complex_ring
                           (congruence_subgroup_1 M INTER
                            congruence_subgroup_0 (M * m))) UNION
             ring_carrier(subfield_generated (laurent_field complex_ring)
              (IMAGE (laurent_const complex_ring) (ring_carrier complex_ring)
               UNION IMAGE (laurent_qexpand complex_ring m)
                (ring_carrier(qexp_function_field_c complex_ring
                               (congruence_subgroup_1 M INTER
                                congruence_subgroup_0 (M * m')))))))) I =
         extension_degree
          (qexp_function_field_c complex_ring (congruence_subgroup_1 M),
           qexp_function_field_c complex_ring
            (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * m'))) I *
         extension_degree
          (subfield_generated (laurent_field complex_ring)
            (IMAGE (laurent_const complex_ring) (ring_carrier complex_ring)
             UNION IMAGE (laurent_qexpand complex_ring m)
              (ring_carrier(qexp_function_field_c complex_ring
                            (congruence_subgroup_1 M)))),
           qexp_function_field_c complex_ring
            (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * m))) I`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(laurent_field complex_ring)` ASSUME_TAC THENL
   [MESON_TAC[LAURENT_FIELD; FIELD_COMPLEX_RING]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!G. IMAGE (laurent_const complex_ring) (ring_carrier complex_ring) UNION
        int_form_ratios_c complex_ring G SUBSET
        ring_carrier(laurent_field complex_ring)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    SIMP_TAC[UNION_SUBSET; INT_FORM_RATIOS_C_SUBSET_LAURENT;
             FIELD_COMPLEX_RING] THEN
    SIMP_TAC[SUBSET; FORALL_IN_IMAGE; LAURENT_CONST; FIELD_COMPLEX_RING];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`complex_ring`; `M:num`; `m:num`; `m':num`]
    QEXPAND_MODULAR_JQ_IN_QEXPAND_ADJOIN) THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN
  MP_TAC(ISPECL [`complex_ring`; `congruence_subgroup_1 M`;
                 `congruence_subgroup_1 M INTER
                     congruence_subgroup_0 (M * m)`; `m:num`]
    QEXP_FUNCTION_FIELD_C_QEXPAND_SUBSET) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FIELD_COMPLEX_RING; GAMMA1_SUBSET_SL2Z;
                    CONGRUENCE_SUBGROUP_1_TRANSLATION] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `congruence_subgroup_1 M` THEN
      REWRITE_TAC[INTER_SUBSET; GAMMA1_SUBSET_SL2Z];
      X_GEN_TAC `A:mat2` THEN DISCH_TAC THEN
      MATCH_MP_TAC GAMMA1_INTER_GAMMA0_STRETCH THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`M:num`; `m':num`]
    QEXP_FUNCTION_FIELD_C_GAMMA1_DEGREE_LE_INDEX) THEN
  MP_TAC(SPECL [`M:num`; `m:num`; `m':num`]
    GAMMA1_INTER_GAMMA0_INDEX_LE_COPRIME) THEN
  MP_TAC(ISPECL [`complex_ring`; `congruence_subgroup_1 M`;
                 `congruence_subgroup_1 M INTER congruence_subgroup_0 (M * m)`]
    QEXP_FUNCTION_FIELD_C_MONO) THEN
  MP_TAC(ISPECL [`complex_ring`; `congruence_subgroup_1 M`;
                 `congruence_subgroup_1 M INTER
                     congruence_subgroup_0 (M * m')`]
    QEXP_FUNCTION_FIELD_C_MONO) THEN
  ASM_REWRITE_TAC[INTER_SUBSET] THEN
  REWRITE_TAC[QEXP_FUNCTION_FIELD_C; SUBFIELD_GENERATED_UNION] THEN
  MAP_EVERY ABBREV_TAC
   [`s1 = IMAGE (laurent_const complex_ring) (ring_carrier complex_ring) UNION
          int_form_ratios_c complex_ring (congruence_subgroup_1 M)`;
    `sA = IMAGE (laurent_const complex_ring) (ring_carrier complex_ring) UNION
          int_form_ratios_c complex_ring
              (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * m))`;
    `sB = IMAGE (laurent_const complex_ring) (ring_carrier complex_ring) UNION
          int_form_ratios_c complex_ring
              (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * m'))`;
    `gq = IMAGE (laurent_const complex_ring) (ring_carrier complex_ring) UNION
          IMAGE (laurent_qexpand complex_ring m)
           (ring_carrier(subfield_generated (laurent_field complex_ring) s1))`;
    `gb = IMAGE (laurent_const complex_ring) (ring_carrier complex_ring) UNION
          IMAGE (laurent_qexpand complex_ring m)
           (ring_carrier(subfield_generated (laurent_field complex_ring) sB))`;
    `th = laurent_qexpand complex_ring (m * (M * m'))
           (modular_jq complex_ring)`] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `s1 SUBSET ring_carrier(laurent_field complex_ring) /\
    sA SUBSET ring_carrier(laurent_field complex_ring) /\
    sB SUBSET ring_carrier(laurent_field complex_ring)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["s1"; "sA"; "sB"] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `gq SUBSET ring_carrier(laurent_field complex_ring) /\
    gb SUBSET ring_carrier(laurent_field complex_ring)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["gq"; "gb"] THEN REWRITE_TAC[UNION_SUBSET] THEN
    SIMP_TAC[SUBSET; FORALL_IN_IMAGE; LAURENT_CONST; FIELD_COMPLEX_RING] THEN
    MP_TAC(ISPECL [`complex_ring`; `m:num`]
      RING_HOMOMORPHISM_LAURENT_QEXPAND) THEN
    ASM_REWRITE_TAC[FIELD_COMPLEX_RING; ring_homomorphism; SUBSET;
                    FORALL_IN_IMAGE] THEN
    MESON_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated (laurent_field complex_ring) gq) SUBSET
    ring_carrier(subfield_generated (laurent_field complex_ring) sA)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
    REWRITE_TAC[SUBFIELD_SUBFIELD_GENERATED_EQ] THEN
    ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED] THEN
    EXPAND_TAC "gq" THEN ASM_REWRITE_TAC[UNION_SUBSET] THEN
    MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC
        `sA:(((1->num)->complex)#((1->num)->complex)->bool)->bool` THEN
    CONJ_TAC THENL [EXPAND_TAC "sA" THEN SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`laurent_field complex_ring`;
        `sA:(((1->num)->complex)#((1->num)->complex)->bool)->bool`]
      SUBFIELD_GENERATED_SUBSET_CARRIER) THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated (laurent_field complex_ring) gq) SUBSET
    ring_carrier(subfield_generated (laurent_field complex_ring) gb)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBFIELD_GENERATED_MONO THEN
    MAP_EVERY EXPAND_TAC ["gq"; "gb"] THEN
    MATCH_MP_TAC(SET_RULE
     `(b:(((1->num)->complex)#((1->num)->complex)->bool)->bool) SUBSET c ==> a
         UNION b SUBSET a UNION c`) THEN
    MATCH_MP_TAC IMAGE_SUBSET THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`complex_ring`; `m:num`;
      `s1:(((1->num)->complex)#((1->num)->complex)->bool)->bool`;
      `sB:(((1->num)->complex)#((1->num)->complex)->bool)->bool`]
    QEXPAND_ADJOIN_EXTENSION_DEGREE) THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN
  ANTS_TAC THENL [EXPAND_TAC "s1" THEN SET_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `finite_extension(subfield_generated (laurent_field complex_ring) gq,
                     subfield_generated (laurent_field complex_ring) gb) I`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:(((1->num)->complex)#((1->num)->complex)->bool)->
         (((1->num)->complex)#((1->num)->complex)->bool)`;
      `subfield_generated (laurent_field complex_ring) gq`;
      `subfield_generated (laurent_field complex_ring) gb`]
      EXTENSION_DEGREE_EQ_0) THEN
    MP_TAC(ISPECL [`I:(((1->num)->complex)#((1->num)->complex)->bool)->
         (((1->num)->complex)#((1->num)->complex)->bool)`;
      `subfield_generated (laurent_field complex_ring) s1`;
      `subfield_generated (laurent_field complex_ring) sB`]
      EXTENSION_DEGREE_EQ_0) THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED_SUBSET] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`laurent_field complex_ring`;
      `gq:(((1->num)->complex)#((1->num)->complex)->bool)->bool`;
      `sA:(((1->num)->complex)#((1->num)->complex)->bool)->bool`;
                 `gb:(((1->num)->complex)#((1->num)->complex)->bool)->bool`]
                     COMPOSITUM_EXTENSION_DEGREE_LE_CHAR0) THEN
  ASM_SIMP_TAC[RING_CHAR_LAURENT_FIELD; FIELD_COMPLEX_RING;
               RING_CHAR_COMPLEX_RING] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
         [`congruence_subgroup_1 M INTER
          congruence_subgroup_0 (M * m)`; `(m:num) * (M * m')`;
    `sA UNION gb:(((1->num)->complex)#((1->num)->complex)->bool)->bool`
    ]
    REL_INDEX_GAMMA0_LE_EXTENSION_DEGREE_C) THEN
  REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST
     [SIMP_TAC[SUBGROUP_OF_INTER; SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
               SUBGROUP_OF_CONGRUENCE_SUBGROUP_0] THEN
      NO_TAC;
      REWRITE_TAC[IN_INTER; CONGRUENCE_SUBGROUP_1_TRANSLATION;
                  CONGRUENCE_SUBGROUP_0_TRANSLATION] THEN
      NO_TAC;
      ASM_REWRITE_TAC[MULT_EQ_0; UNION_SUBSET] THEN NO_TAC;
      MATCH_MP_TAC SUBFIELD_GENERATED_MONO THEN SET_TAC[];
      MP_TAC(ISPECL [`laurent_field complex_ring`;
          `gb:(((1->num)->complex)#((1->num)->complex)->bool)->bool`;
    `sA UNION gb:(((1->num)->complex)#((1->num)->complex)->bool)->bool`
    ] SUBFIELD_GENERATED_MONO) THEN
      ASM SET_TAC[]];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`laurent_field complex_ring`;
      `gq:(((1->num)->complex)#((1->num)->complex)->bool)->bool`;
      `sA:(((1->num)->complex)#((1->num)->complex)->bool)->bool`;
    `sA UNION gb:(((1->num)->complex)#((1->num)->complex)->bool)->bool`
    ] EXTENSION_DEGREE_SUBFIELD_TOWER) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBFIELD_GENERATED_MONO THEN
    SET_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `extension_degree(subfield_generated (laurent_field complex_ring) sA,
      subfield_generated (laurent_field complex_ring) (sA UNION gb)) I =
    extension_degree(subfield_generated (laurent_field complex_ring) s1,
      subfield_generated (laurent_field complex_ring) sB) I`
  SUBST1_TAC THENL [ASM_ARITH_TAC; ARITH_TAC]);;

(* The degrees over a field l equal the degrees over Q.                      *)

let LAURENT_BASE_CHANGE_X1_HECKE_DEGREES = prove
 (`!(l:B ring) (h:real->B) M m m'.
     field l /\ ring_homomorphism(rational_field,l) h /\ ~(m = 0)
     ==> extension_degree(subfield_generated (laurent_field l) (IMAGE
         (laurent_const l) (ring_carrier l) UNION IMAGE (laurent_qexpand l m)
         (ring_carrier(laurent_base_change (rational_field,l) h
         (qexp_function_field_c rational_field (congruence_subgroup_1
         M))))),subfield_generated (laurent_field l)
         (ring_carrier(laurent_base_change (rational_field,l) h
         (qexp_function_field_c rational_field
          (congruence_subgroup_1 M INTER congruence_subgroup_0 (M *
         m)))) UNION ring_carrier(subfield_generated (laurent_field l) (IMAGE
         (laurent_const l) (ring_carrier l) UNION IMAGE (laurent_qexpand l m)
         (ring_carrier(laurent_base_change (rational_field,l) h
         (qexp_function_field_c rational_field
          (congruence_subgroup_1 M INTER congruence_subgroup_0 (M *
         m'))))))))) I = extension_degree(subfield_generated (laurent_field
         rational_field) (IMAGE (laurent_const rational_field) (ring_carrier
         rational_field) UNION IMAGE (laurent_qexpand rational_field m)
         (ring_carrier(qexp_function_field_c rational_field
                       (congruence_subgroup_1
         M)))),subfield_generated (laurent_field rational_field)
         (ring_carrier(qexp_function_field_c rational_field
                       (congruence_subgroup_1 M INTER
         congruence_subgroup_0 (M * m))) UNION
             ring_carrier(subfield_generated (laurent_field
         rational_field) (IMAGE (laurent_const rational_field) (ring_carrier
         rational_field) UNION IMAGE (laurent_qexpand rational_field m)
         (ring_carrier(qexp_function_field_c rational_field
                       (congruence_subgroup_1 M INTER
         congruence_subgroup_0 (M * m')))))))) I /\
         extension_degree(laurent_base_change (rational_field,l) h
             (qexp_function_field_c rational_field (congruence_subgroup_1
             M)),laurent_base_change (rational_field,l) h
             (qexp_function_field_c rational_field
              (congruence_subgroup_1 M INTER congruence_subgroup_0 (M *
             m')))) I = extension_degree(qexp_function_field_c rational_field
             (congruence_subgroup_1 M),qexp_function_field_c rational_field
                 (congruence_subgroup_1 M INTER
             congruence_subgroup_0 (M * m'))) I /\
         extension_degree(subfield_generated (laurent_field l) (IMAGE
             (laurent_const l) (ring_carrier l) UNION IMAGE (laurent_qexpand l
             m) (ring_carrier(laurent_base_change (rational_field,l) h
             (qexp_function_field_c rational_field (congruence_subgroup_1
             M))))),laurent_base_change (rational_field,l) h
             (qexp_function_field_c rational_field
              (congruence_subgroup_1 M INTER congruence_subgroup_0 (M *
             m)))) I = extension_degree(subfield_generated (laurent_field
             rational_field) (IMAGE (laurent_const rational_field)
             (ring_carrier rational_field) UNION IMAGE (laurent_qexpand
             rational_field m) (ring_carrier(qexp_function_field_c
             rational_field (congruence_subgroup_1 M)))),qexp_function_field_c
                 rational_field
             (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * m))) I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(laurent_field rational_field)` ASSUME_TAC THENL
   [MESON_TAC[LAURENT_FIELD; FIELD_RATIONAL_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!G. ring_carrier(qexp_function_field_c rational_field G) SUBSET
        ring_carrier(laurent_field rational_field)`
  ASSUME_TAC THENL
   [REWRITE_TAC[QEXP_FUNCTION_FIELD_C; RING_CARRIER_SUBFIELD_GENERATED_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!G. IMAGE (laurent_const rational_field) (ring_carrier rational_field)
       UNION int_form_ratios_c rational_field (G) SUBSET
       ring_carrier(laurent_field rational_field)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    SIMP_TAC[UNION_SUBSET; INT_FORM_RATIOS_C_SUBSET_LAURENT;
             FIELD_RATIONAL_FIELD] THEN
    SIMP_TAC[SUBSET; FORALL_IN_IMAGE; LAURENT_CONST; FIELD_RATIONAL_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (laurent_const rational_field) (ring_carrier rational_field) UNION
       IMAGE (laurent_qexpand rational_field m)
       (ring_carrier(qexp_function_field_c rational_field
                     (congruence_subgroup_1 M))) SUBSET
       ring_carrier(laurent_field rational_field) /\
    IMAGE (laurent_const rational_field) (ring_carrier rational_field) UNION
        IMAGE (laurent_qexpand rational_field m)
        (ring_carrier(qexp_function_field_c rational_field
                      (congruence_subgroup_1 M INTER
        congruence_subgroup_0 (M * m')))) SUBSET
            ring_carrier(laurent_field rational_field)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[UNION_SUBSET] THEN
    SIMP_TAC[SUBSET; FORALL_IN_IMAGE; LAURENT_CONST; FIELD_RATIONAL_FIELD] THEN
    MP_TAC(ISPECL [`rational_field`; `m:num`]
      RING_HOMOMORPHISM_LAURENT_QEXPAND) THEN
    ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; ring_homomorphism; SUBSET;
                    FORALL_IN_IMAGE] THEN
    ASM_MESON_TAC[SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rational_field`; `l:B ring`; `h:real->B`; `m:num`;
                 `qexp_function_field_c rational_field
                     (congruence_subgroup_1 M INTER congruence_subgroup_0
                     (M * m'))`] LAURENT_BASE_CHANGE_QEXPAND_ADJOIN) THEN
  MP_TAC(ISPECL [`rational_field`; `l:B ring`; `h:real->B`; `m:num`;
                 `qexp_function_field_c rational_field
                     (congruence_subgroup_1 M)`]
                     LAURENT_BASE_CHANGE_QEXPAND_ADJOIN) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN
  REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
  MP_TAC(ISPECL [`rational_field`; `l:B ring`; `h:real->B`;
                 `IMAGE (laurent_const rational_field) (ring_carrier
                     rational_field) UNION int_form_ratios_c rational_field
                     (congruence_subgroup_1 M INTER
                      congruence_subgroup_0 (M * m))`; `IMAGE (laurent_const
                     rational_field) (ring_carrier rational_field) UNION IMAGE
                     (laurent_qexpand rational_field m)
                     (ring_carrier(qexp_function_field_c rational_field
                     (congruence_subgroup_1 M INTER
                      congruence_subgroup_0 (M * m'))))`]
                     LAURENT_BASE_CHANGE_SUP) THEN
  REWRITE_TAC[GSYM QEXP_FUNCTION_FIELD_C] THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`rational_field`; `congruence_subgroup_1 M`;
                 `congruence_subgroup_1 M INTER
                     congruence_subgroup_0 (M * m)`; `m:num`]
    QEXP_FUNCTION_FIELD_C_QEXPAND_SUBSET) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FIELD_RATIONAL_FIELD; GAMMA1_SUBSET_SL2Z;
                CONGRUENCE_SUBGROUP_1_TRANSLATION] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `congruence_subgroup_1 M` THEN
      REWRITE_TAC[INTER_SUBSET; GAMMA1_SUBSET_SL2Z];
      X_GEN_TAC `A:mat2` THEN DISCH_TAC THEN
      MATCH_MP_TAC GAMMA1_INTER_GAMMA0_STRETCH THEN ASM_REWRITE_TAC[]];
    DISCH_TAC] THEN
  SUBGOAL_THEN `ring_carrier(subfield_generated (laurent_field rational_field)
      (IMAGE (laurent_const rational_field) (ring_carrier rational_field)
      UNION IMAGE (laurent_qexpand rational_field m)
      (ring_carrier(qexp_function_field_c rational_field
                    (congruence_subgroup_1 M))))) SUBSET
      ring_carrier(qexp_function_field_c rational_field
                   (congruence_subgroup_1 M INTER congruence_subgroup_0
      (M * m)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[UNION_SUBSET] THEN
      SIMP_TAC[SUBSET; FORALL_IN_IMAGE] THEN REPEAT STRIP_TAC THEN
      REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
      MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN
      ASM_REWRITE_TAC[GSYM QEXP_FUNCTION_FIELD_C; IN_UNION] THEN
      DISJ1_TAC THEN ASM SET_TAC[];
      REWRITE_TAC[QEXP_FUNCTION_FIELD_C; SUBFIELD_SUBFIELD_GENERATED_EQ] THEN
      ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED]];
    ALL_TAC] THEN
  SUBGOAL_THEN
  `ring_carrier(qexp_function_field_c rational_field (congruence_subgroup_1 M
      INTER congruence_subgroup_0 (M * m))) SUBSET
          ring_carrier(subfield_generated
      (laurent_field rational_field) (ring_carrier(qexp_function_field_c
      rational_field
          (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * m))) UNION
      ring_carrier(subfield_generated (laurent_field rational_field) (IMAGE
      (laurent_const rational_field) (ring_carrier rational_field) UNION IMAGE
      (laurent_qexpand rational_field m) (ring_carrier(qexp_function_field_c
      rational_field
          (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * m'))))))))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`laurent_field rational_field`;
      `ring_carrier(qexp_function_field_c rational_field
                    (congruence_subgroup_1 M INTER
          congruence_subgroup_0 (M * m))) UNION ring_carrier(subfield_generated
          (laurent_field rational_field) (IMAGE (laurent_const rational_field)
          (ring_carrier rational_field) UNION IMAGE (laurent_qexpand
          rational_field m) (ring_carrier(qexp_function_field_c rational_field
          (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * m'))))))`]
      SUBFIELD_GENERATED_SUBSET_CARRIER) THEN
    MP_TAC(SPEC `congruence_subgroup_1 M INTER
           congruence_subgroup_0 (M * m)` (ASSUME `!G.
        ring_carrier(qexp_function_field_c rational_field G) SUBSET
        ring_carrier(laurent_field rational_field)`)) THEN
    SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rational_field`; `congruence_subgroup_1 M`;
                 `congruence_subgroup_1 M INTER
                     congruence_subgroup_0 (M * m')`]
    QEXP_FUNCTION_FIELD_C_MONO) THEN
  REWRITE_TAC[INTER_SUBSET] THEN DISCH_TAC THEN
  REPEAT CONJ_TAC THEN REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
  MATCH_MP_TAC LAURENT_BASE_CHANGE_EXTENSION_DEGREE THEN
  REWRITE_TAC[GSYM QEXP_FUNCTION_FIELD_C] THEN
  ASM_REWRITE_TAC[UNION_SUBSET; RING_CARRIER_SUBFIELD_GENERATED_SUBSET] THEN
  ASM_MESON_TAC[SUBSET_TRANS]);;

let RELFINRANK_X1_HECKE_COMPOSITUM_EQ_MUL =
  let CXHOM = prove
   (`ring_homomorphism(rational_field,complex_ring) Cx`,
    REWRITE_TAC[ring_homomorphism; RATIONAL_FIELD_CLAUSES;
                COMPLEX_RING_CLAUSES; SUBSET; IN_IMAGE; IN_UNIV; CX_ADD;
                CX_MUL; CX_NEG] THEN
    REWRITE_TAC[]) in
  prove
 (`!(l:B ring) (h:real->B) M m m'.
     field l /\ ring_homomorphism(rational_field,l) h /\
     ~(M = 0) /\ ~(m = 0) /\ ~(m' = 0) /\ coprime(m,m')
     ==> extension_degree
          (subfield_generated (laurent_field l)
            (IMAGE (laurent_const l) (ring_carrier l) UNION
             IMAGE (laurent_qexpand l m)
              (ring_carrier(laurent_base_change (rational_field,l) h
                             (x1_function_field M)))),
           subfield_generated (laurent_field l)
            (ring_carrier(laurent_base_change (rational_field,l) h
               (x1x0_function_field_c rational_field M (M * m))) UNION
             ring_carrier(subfield_generated (laurent_field l)
              (IMAGE (laurent_const l) (ring_carrier l) UNION
               IMAGE (laurent_qexpand l m)
                (ring_carrier(laurent_base_change (rational_field,l) h
                  (x1x0_function_field_c rational_field M (M * m')))))))) I =
         extension_degree
          (laurent_base_change (rational_field,l) h (x1_function_field M),
           laurent_base_change (rational_field,l) h
            (x1x0_function_field_c rational_field M (M * m'))) I *
         extension_degree
          (subfield_generated (laurent_field l)
            (IMAGE (laurent_const l) (ring_carrier l) UNION
             IMAGE (laurent_qexpand l m)
              (ring_carrier(laurent_base_change (rational_field,l) h
                             (x1_function_field M)))),
           laurent_base_change (rational_field,l) h
            (x1x0_function_field_c rational_field M (M * m))) I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[x1_function_field; x1_function_field_c; x1x0_function_field_c]
      THEN
  MP_TAC(ISPECL [`l:B ring`; `h:real->B`; `M:num`; `m:num`; `m':num`]
    LAURENT_BASE_CHANGE_X1_HECKE_DEGREES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC
   (CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC)) THEN
  MP_TAC(ISPECL [`complex_ring`; `Cx`; `M:num`; `m:num`; `m':num`]
    LAURENT_BASE_CHANGE_X1_HECKE_DEGREES) THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING; CXHOM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM)
   (CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (SUBST1_TAC o SYM))) THEN
  SIMP_TAC[LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C; FIELD_COMPLEX_RING;
           CXHOM] THEN
  MATCH_MP_TAC X1_HECKE_COMPOSITUM_DEGREE_MUL_C THEN ASM_REWRITE_TAC[]);;

the_interface := jonehecke_comm_saved_interface;;
