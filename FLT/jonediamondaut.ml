(* ========================================================================== *)
(* Diamond automorphisms on X_1(M) and their base change: for d coprime to M *)
(* the slash action of a matrix of Gamma0(M) with upper-left entry d mod M   *)
(* is an automorphism of the rational q-expansion function field (the        *)
(* diamond automorphism), and over any field k with a map from Q one         *)
(* automorphism of the base-changed function field of X_1(M) INTER X_0(Mm)   *)
(* intertwines both Hecke embeddings with the base-changed diamond           *)
(* automorphism.                                                             *)
(*                                                                            *)
(* Theorems:                                                                 *)
(*   EXISTS_IS_DIAMOND_AUT                                                   *)
(*   EXISTS_ALG_EQUIV_INTERTWINES_ALONG_DIAMOND_AUT_BAR                      *)
(*                                                                            *)
(* General lemmas and helpers (top-level):                                   *)
(* LAURENT_EMBED_QCOEFF_EQ_0,                                                *)
(* LAURENT_EMBED_QCOEFF_ADD_CONST, FIELD_DIV_ARITH, FORM_RATIOS_C_SUBFIELD,   *)
(* FIELD_DIV_EQ_CROSS, FORM_RATIO_SLASH_WELLDEFINED,                          *)
(* FORM_SLASH_QCOEFF_NONZERO, FORM_RATIO_SLASH_PULL_EXISTS,                   *)
(* LAURENT_EMBED_QCOEFF_IN, QEXP1_RATIO_ADD_MUL, FORM_RATIO_SLASH_PULL_HOM,   *)
(* FORM_RATIO_SLASH_PULL_NEG_INV, INT_SERIES_C_COMPLEX_OF_INTEGRAL_QEXP,      *)
(* LAURENT_COEFFMAP_CX_INTEGRAL_RATIO,                                        *)
(* QEXP_FUNCTION_FIELD_C_COEFFMAP_CX_RATIO,                                   *)
(* QEXP_FUNCTION_FIELD_C_INT_FORM_RATIOS,                                     *)
(* QEXP_FUNCTION_FIELD_C_SLASH_PULL_RATIONAL,                                 *)
(* QEXP_FUNCTION_FIELD_C_SLASH_PULL_HOM, FORM_RATIO_SLASH_PULL_ADJ_INVERSE,   *)
(* QEXP_FUNCTION_FIELD_C_SLASH_AUTOMORPHISM,                                  *)
(* GAMMA1_SLASH_GAMMA0_RATIO_RATIONAL, GAMMA1_FORM_SLASH_GAMMA0_A_CONG,       *)
(* GAMMA1_CONJ_GAMMA0, GAMMA1_INTER_GAMMA0_SLASH_GAMMA0,                      *)
(* FORM_RATIO_SLASH_RATIONAL_OF_CMUL, GAMMA1_SUBSET_GAMMA1_INTER_GAMMA0,      *)
(* GAMMA1_INTER_GAMMA0_SLASH_RATIO_RATIONAL, GAMMA0_MUL_EXISTS_MAT2_A_CONG,   *)
(* RING_HOMOMORPHISM_SUBFIELD_GENERATED_RESTRICT,                             *)
(* RING_HOMOMORPHISMS_EQ_ON_SUBFIELD_GENERATED, SLASH_AUT_EQ_DIAMOND_AUT_X1,  *)
(* LAURENT_QEXPAND_LAURENT_EMBED, QCOEFF_SLASH_DILATE, GAMMA0_MUL_STRETCH,    *)
(* LAURENT_EMBED_SLASH_DILATE, LAURENT_QEXPAND_EQ_0,                          *)
(* SLASH_AUT_QEXPAND_DIAMOND_AUT_X1, GALOIS_GROUP_OF_RING_ISOMORPHISM,        *)
(* QEXP_FUNCTION_FIELD_C_BASE_CHANGE_AUT_EXISTS,                              *)
(* BASE_CHANGE_AUT_EQ_ON_SUBFIELD, BASE_CHANGE_AUT_QEXPAND_INTERTWINE,        *)
(* BASE_CHANGE_AUT_I, DIAMOND_AUT_IN_GALOIS_GROUP,                            *)
(* BASE_CHANGE_AUT_QEXP_FUNCTION_FIELD_C. No new definitions.                 *)
(*                                                                            *)
(* Copies: GAMMA1_CONJ_GAMMA0 is a promoted copy of the local lemma           *)
(* QH502_GAMMA1_CONJ of MODULAR_FORM_SLASH_GAMMA0 (FLT/jonediamondcomm.ml);   *)
(* the Cx homomorphism (RING_HOMOMORPHISM_RATIONAL_COMPLEX_CX,                *)
(* FLT/modcurve_unitseries.ml, not in the closure of this file) is a local    *)
(* copy in the theorems that use it.                                          *)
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
needs "FLT/jonediamondcomm.ml";;
needs "FLT/modcurve_basechangeauto.ml";;
needs "FLT/jonehecke_comm.ml";;

let jonediamondaut_saved_interface = !the_interface;;
prioritize_real();;

(* A width-1 q-expansion series is zero iff all its coefficients are zero.    *)

(* The width-1 q-expansion series is zero iff all q-coefficients vanish. *)
let LAURENT_EMBED_QCOEFF_EQ_0 =
  prove
 (`!f. laurent_embed complex_ring (\m:1->num. qcoefficient (&1) f (m one)) =
       ring_0 (laurent_field complex_ring) <=>
       !n. qcoefficient (&1) f n = Cx(&0)`,
  GEN_TAC THEN
  MP_TAC(CONJUNCT2(MATCH_MP LAURENT_FIELD FIELD_COMPLEX_RING)) THEN
  REWRITE_TAC[ring_monomorphism; ring_homomorphism] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!a:(1->num)->complex. a IN ring_carrier(powser_ring complex_ring (:1))`
  ASSUME_TAC THENL
   [REWRITE_TAC[POWSER_RING; IN_ELIM_THM; SUBSET_UNIV; ring_powerseries;
                COMPLEX_RING_CLAUSES; IN_UNIV; INFINITE;
                    FINITE_MONOMIAL_VARS_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_0 (laurent_field complex_ring) =
                laurent_embed complex_ring (poly_0 complex_ring)`
  SUBST1_TAC THENL [ASM_SMT_TAC[POWSER_RING]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `(\m:1->num. qcoefficient (&1) f (m one)) = poly_0 complex_ring` THEN
  CONJ_TAC THENL
   [EQ_TAC THENL [ASM_MESON_TAC[]; SIMP_TAC[]];
    REWRITE_TAC[poly_0; poly_const; FUN_EQ_THM; COMPLEX_RING_CLAUSES;
                COND_ID] THEN
    EQ_TAC THEN DISCH_TAC THENL
     [X_GEN_TAC `n:num` THEN FIRST_X_ASSUM(MP_TAC o SPEC `(\v:1. n:num)`) THEN
      REWRITE_TAC[];
      ASM_REWRITE_TAC[]]]);;

(* Width-1 q-expansion series: sums and constants.                            *)

(* The width-1 q-expansion series of a sum, a constant and a complex         *)
(* multiple.                                                                 *)
let LAURENT_EMBED_QCOEFF_ADD_CONST =
  prove
 (`(!f g. qexp1 f /\ qexp1 g
          ==> laurent_embed complex_ring
                (\m:1->num. qcoefficient (&1) (\z. f z + g z) (m one)) =
              ring_add (laurent_field complex_ring)
               (laurent_embed complex_ring
                (\m:1->num. qcoefficient (&1) f (m one)))
               (laurent_embed complex_ring
                 (\m:1->num. qcoefficient (&1) g (m one)))) /\
   (!c. laurent_embed complex_ring
          (\m:1->num. qcoefficient (&1) (\z. c) (m one)) =
        laurent_const complex_ring c)`,
  SUBGOAL_THEN
   `!a:(1->num)->complex. a IN ring_carrier(powser_ring complex_ring (:1))`
  ASSUME_TAC THENL
   [REWRITE_TAC[POWSER_RING; IN_ELIM_THM; SUBSET_UNIV; ring_powerseries;
                COMPLEX_RING_CLAUSES; IN_UNIV; INFINITE;
                    FINITE_MONOMIAL_VARS_1];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(CONJUNCT1(CONJUNCT2(MATCH_MP LRE_EMBED_HOM FIELD_COMPLEX_RING))) THEN
    REWRITE_TAC[ring_homomorphism] THEN
    DISCH_THEN(fun th ->
      ASM_SIMP_TAC[GSYM(el 4 (CONJUNCTS th))]) THEN
    AP_TERM_TAC THEN
    ASM_SIMP_TAC[POWSER_RING; FUN_EQ_THM; poly_add; QEXP1_ADD;
                 COMPLEX_RING_CLAUSES];
    GEN_TAC THEN REWRITE_TAC[laurent_const] THEN AP_TERM_TAC THEN
    SIMP_TAC[QCOEFF_CONST; REAL_LT_01; poly_const; FUN_EQ_THM;
             COMPLEX_RING_CLAUSES] THEN
    X_GEN_TAC `m:1->num` THEN REWRITE_TAC[monomial_1] THEN
    AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; FORALL_ONE_THM]]);;

(* Fraction arithmetic in a field.                                            *)

(* Fraction arithmetic in a field.                                           *)
let FIELD_DIV_ARITH = prove
 (`!(r:A ring) a b c d.
        field r /\ a IN ring_carrier r /\ b IN ring_carrier r /\
        c IN ring_carrier r /\ d IN ring_carrier r /\
        ~(b = ring_0 r) /\ ~(d = ring_0 r)
        ==> ring_add r (ring_div r a b) (ring_div r c d) =
            ring_div r (ring_add r (ring_mul r a d) (ring_mul r c b))
                       (ring_mul r b d) /\
            ring_mul r (ring_div r a b) (ring_div r c d) =
            ring_div r (ring_mul r a c) (ring_mul r b d) /\
            ring_neg r (ring_div r a b) = ring_div r (ring_neg r a) b /\
            (~(a = ring_0 r) ==> ring_inv r (ring_div r a b) = ring_div r b a)`,
  REPEAT STRIP_TAC THEN FIELD_TAC);;

(* Ratios of width-1 q-expansions of forms of equal weight for a group        *)
(* containing T form a subfield containing the constants.                     *)

(* The ratios of width-1 q-expansions of forms of equal weight for a group   *)
(* containing T form a subfield of the complex Laurent field that contains   *)
(* the constants.                                                            *)
let FORM_RATIOS_C_SUBFIELD =
  prove
 (`!G s. ring_mat2 (&1) (&1) (&0) (&1) IN G /\
         s = {x | ?k f g. modular_form k G f /\ modular_form k G g /\
                          ~(!n. qcoefficient (&1) g n = Cx(&0)) /\
                          x = ring_div (laurent_field complex_ring)
                               (laurent_embed complex_ring
                                 (\m:1->num. qcoefficient (&1) f (m one)))
                               (laurent_embed complex_ring
                                 (\m:1->num. qcoefficient (&1) g (m one)))}
         ==> s subfield_of (laurent_field complex_ring) /\
             !c. laurent_const complex_ring c IN s`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN `field(laurent_field complex_ring)` ASSUME_TAC THENL
   [MESON_TAC[LAURENT_FIELD; FIELD_COMPLEX_RING]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a:(1->num)->complex. a IN ring_carrier(powser_ring complex_ring (:1))`
  ASSUME_TAC THENL
   [REWRITE_TAC[POWSER_RING; IN_ELIM_THM; SUBSET_UNIV; ring_powerseries;
                COMPLEX_RING_CLAUSES; IN_UNIV; INFINITE;
                    FINITE_MONOMIAL_VARS_1];
    ALL_TAC] THEN
  MP_TAC(CONJUNCT1(CONJUNCT2(MATCH_MP LRE_EMBED_HOM FIELD_COMPLEX_RING))) THEN
  REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE; ASSUME
   `!a:(1->num)->complex. a IN ring_carrier(powser_ring complex_ring (:1))`]
  THEN
  REWRITE_TAC[POWSER_RING; poly_0; poly_1; COMPLEX_RING_CLAUSES] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `!c. laurent_const complex_ring c IN
                    ring_carrier(laurent_field complex_ring) /\
                    laurent_embed complex_ring
                      (\m:1->num. qcoefficient (&1) (\z. c) (m one)) =
                    laurent_const complex_ring c`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[LAURENT_EMBED_QCOEFF_ADD_CONST; laurent_const];
    ALL_TAC] THEN
  SUBGOAL_THEN `laurent_const complex_ring (Cx(&0)) =
                ring_0 (laurent_field complex_ring) /\
                laurent_const complex_ring (Cx(&1)) =
                ring_1 (laurent_field complex_ring)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[laurent_const]; ALL_TAC] THEN
  SUBGOAL_THEN `~(!n. qcoefficient (&1) (\z. Cx(&1)) n = Cx(&0))` ASSUME_TAC
  THENL
   [DISCH_THEN(MP_TAC o SPEC `0`) THEN
    SIMP_TAC[QCOEFF_CONST; REAL_LT_01] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `!k f. modular_form k G f ==> qexp1 f` ASSUME_TAC THENL
   [ASM_SMT_TAC[QEXP1_MODULAR_FORM_TPOW]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN CONJ_TAC THENL
  [GEN_TAC THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  MAP_EVERY EXISTS_TAC [`0`; `\z:complex. c:complex`;
                        `\z:complex. Cx(&1)`] THEN
  ASM_REWRITE_TAC[MODULAR_FORM_CONST] THEN
  ASM_SIMP_TAC[ring_div; RING_INV_1; RING_MUL_RID];
  DISCH_TAC THEN MATCH_MP_TAC SUBFIELD_OF_FIELD_INV THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[subring_of]] THEN
  REPEAT CONJ_TAC THENL
  [ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM; LEFT_IMP_EXISTS_THM] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_DIV];
   FIRST_ASSUM(fun th -> if is_eq(concl th) && rand(concl th) =
     `ring_0 (laurent_field complex_ring)` then SUBST1_TAC(SYM th)
     else NO_TAC) THEN
  REWRITE_TAC[ASSUME `!c. laurent_const complex_ring c IN s`];
   FIRST_ASSUM(fun th -> if is_eq(concl th) && rand(concl th) =
     `ring_1 (laurent_field complex_ring)` then SUBST1_TAC(SYM th)
     else NO_TAC) THEN
  REWRITE_TAC[ASSUME `!c. laurent_const complex_ring c IN s`];
   REWRITE_TAC[ASSUME `s = {x | ?k f g. modular_form k G f /\ modular_form k G
       g /\
                          ~(!n. qcoefficient (&1) g n = Cx(&0)) /\
                          x = ring_div (laurent_field complex_ring)
                               (laurent_embed complex_ring
                                 (\m:1->num. qcoefficient (&1) f (m one)))
                               (laurent_embed complex_ring
                                 (\m:1->num. qcoefficient (&1) g (m one)))}`]
                                 THEN
  REWRITE_TAC[IN_ELIM_THM; LEFT_IMP_EXISTS_THM] THEN REPEAT STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`k:num`; `\z:complex. --Cx(&1) * f z`;
                        `g:complex->complex`] THEN
  ASM_SIMP_TAC[MODULAR_FORM_CMUL] THEN
  SUBGOAL_THEN
   `laurent_embed complex_ring
      (\m:1->num. qcoefficient (&1) (\z. --Cx(&1) * f z) (m one)) =
    ring_neg (laurent_field complex_ring)
      (laurent_embed complex_ring (\m:1->num. qcoefficient (&1) f (m one)))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`f:complex->complex`; `\z:complex. --Cx(&1) * f z`]
      (CONJUNCT1 LAURENT_EMBED_QCOEFF_ADD_CONST)) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `k:num` THEN
      ASM_SIMP_TAC[MODULAR_FORM_CMUL];
      ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_RING `f + --Cx(&1) * f = Cx(&0)`] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `!h. laurent_embed complex_ring
                        (\m:1->num. qcoefficient (&1) h (m one)) IN
                      ring_carrier(laurent_field complex_ring)`
    (fun th -> MP_TAC(SPEC `f:complex->complex` th) THEN
               MP_TAC(SPEC `\z:complex. --Cx(&1) * f z` th))
    THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    ASM_SIMP_TAC[GSYM RING_ADD_EQ_0];
    ASM_SIMP_TAC[ring_div; RING_MUL_LNEG; RING_INV]];
   REWRITE_TAC[ASSUME `s = {x | ?k f g. modular_form k G f /\ modular_form k G
       g /\
                          ~(!n. qcoefficient (&1) g n = Cx(&0)) /\
                          x = ring_div (laurent_field complex_ring)
                               (laurent_embed complex_ring
                                 (\m:1->num. qcoefficient (&1) f (m one)))
                               (laurent_embed complex_ring
                                 (\m:1->num. qcoefficient (&1) g (m one)))}`]
                                 THEN
  REWRITE_TAC[IN_ELIM_THM] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `k:num` (X_CHOOSE_THEN `f:complex->complex`
     (X_CHOOSE_THEN `g:complex->complex` STRIP_ASSUME_TAC)))
   (X_CHOOSE_THEN `k':num` (X_CHOOSE_THEN `f':complex->complex`
     (X_CHOOSE_THEN `g':complex->complex` STRIP_ASSUME_TAC)))) THEN
  MAP_EVERY EXISTS_TAC
   [`k + k':num`;
    `\z:complex. (f:complex->complex) z * (g':complex->complex) z +
                 (f':complex->complex) z * (g:complex->complex) z`;
    `\z:complex. (g:complex->complex) z * (g':complex->complex) z`] THEN
  SUBGOAL_THEN `!h. laurent_embed complex_ring
                      (\m:1->num. qcoefficient (&1) h (m one)) IN
                    ring_carrier(laurent_field complex_ring)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `qexp1 f /\ qexp1 g /\ qexp1 f' /\ qexp1 g'` STRIP_ASSUME_TAC
  THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
         ASM_SMT_TAC[]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM LAURENT_EMBED_QCOEFF_EQ_0]) THEN
  REWRITE_TAC[GSYM LAURENT_EMBED_QCOEFF_EQ_0] THEN
  ASM_SIMP_TAC[QEXP1_LAURENT_SERIES_MUL; QEXP1_MUL;
               CONJUNCT1 LAURENT_EMBED_QCOEFF_ADD_CONST] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MODULAR_FORM_ADD THEN CONJ_TAC THENL
     [ALL_TAC; ONCE_REWRITE_TAC[ADD_SYM]] THEN
    MATCH_MP_TAC MODULAR_FORM_PRODUCT THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC MODULAR_FORM_PRODUCT THEN ASM_REWRITE_TAC[];
    ASM_SMT_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
    ASM_SIMP_TAC[FIELD_DIV_ARITH]];
   REWRITE_TAC[ASSUME `s = {x | ?k f g. modular_form k G f /\ modular_form k G
       g /\
                          ~(!n. qcoefficient (&1) g n = Cx(&0)) /\
                          x = ring_div (laurent_field complex_ring)
                               (laurent_embed complex_ring
                                 (\m:1->num. qcoefficient (&1) f (m one)))
                               (laurent_embed complex_ring
                                 (\m:1->num. qcoefficient (&1) g (m one)))}`]
                                 THEN
  REWRITE_TAC[IN_ELIM_THM] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `k:num` (X_CHOOSE_THEN `f:complex->complex`
     (X_CHOOSE_THEN `g:complex->complex` STRIP_ASSUME_TAC)))
   (X_CHOOSE_THEN `k':num` (X_CHOOSE_THEN `f':complex->complex`
     (X_CHOOSE_THEN `g':complex->complex` STRIP_ASSUME_TAC)))) THEN
  MAP_EVERY EXISTS_TAC
   [`k + k':num`;
    `\z:complex. (f:complex->complex) z * (f':complex->complex) z`;
    `\z:complex. (g:complex->complex) z * (g':complex->complex) z`] THEN
  SUBGOAL_THEN `!h. laurent_embed complex_ring
                      (\m:1->num. qcoefficient (&1) h (m one)) IN
                    ring_carrier(laurent_field complex_ring)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `qexp1 f /\ qexp1 g /\ qexp1 f' /\ qexp1 g'` STRIP_ASSUME_TAC
  THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
         ASM_SMT_TAC[]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM LAURENT_EMBED_QCOEFF_EQ_0]) THEN
  REWRITE_TAC[GSYM LAURENT_EMBED_QCOEFF_EQ_0] THEN
  ASM_SIMP_TAC[QEXP1_LAURENT_SERIES_MUL; QEXP1_MUL;
               CONJUNCT1 LAURENT_EMBED_QCOEFF_ADD_CONST] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MODULAR_FORM_PRODUCT THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC MODULAR_FORM_PRODUCT THEN ASM_REWRITE_TAC[];
    ASM_SMT_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
    ASM_SIMP_TAC[FIELD_DIV_ARITH]];
   X_GEN_TAC `x:(((1->num)->complex)#((1->num)->complex)->bool)` THEN
  ASM_CASES_TAC `x = ring_0 (laurent_field complex_ring)` THENL
   [ASM_REWRITE_TAC[RING_INV_0] THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th -> if is_eq(concl th) && rand(concl th) =
       `ring_0 (laurent_field complex_ring)` && is_comb(lhand(concl th))
       then SUBST1_TAC(SYM th) else NO_TAC) THEN
    REWRITE_TAC[ASSUME `!c. laurent_const complex_ring c IN s`];
    ALL_TAC] THEN
  REWRITE_TAC[ASSUME `s = {x | ?k f g. modular_form k G f /\ modular_form k G
      g /\
                          ~(!n. qcoefficient (&1) g n = Cx(&0)) /\
                          x = ring_div (laurent_field complex_ring)
                               (laurent_embed complex_ring
                                 (\m:1->num. qcoefficient (&1) f (m one)))
                               (laurent_embed complex_ring
                                 (\m:1->num. qcoefficient (&1) g (m one)))}`]
                                 THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` (X_CHOOSE_THEN `f:complex->complex`
     (X_CHOOSE_THEN `g:complex->complex` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC [`k:num`; `g:complex->complex`; `f:complex->complex`]
      THEN
  SUBGOAL_THEN `!h. laurent_embed complex_ring
                      (\m:1->num. qcoefficient (&1) h (m one)) IN
                    ring_carrier(laurent_field complex_ring)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC `~(x = ring_0 (laurent_field complex_ring))` THEN
  ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM LAURENT_EMBED_QCOEFF_EQ_0]) THEN
  REWRITE_TAC[GSYM LAURENT_EMBED_QCOEFF_EQ_0] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(laurent_embed complex_ring
                   (\m:1->num. qcoefficient (&1) f (m one)) =
                  ring_0 (laurent_field complex_ring))` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC
     `~(ring_div (laurent_field complex_ring)
         (laurent_embed complex_ring (\m:1->num. qcoefficient (&1) f (m one)))
         (laurent_embed complex_ring (\m:1->num. qcoefficient (&1) g (m one)))
             =
        ring_0 (laurent_field complex_ring))` THEN
    ASM_SIMP_TAC[ring_div; RING_MUL_LZERO; RING_INV];
    MP_TAC(ISPECL [`laurent_field complex_ring`;
    `laurent_embed complex_ring (\m:1->num. qcoefficient (&1) f (m one))`;
    `laurent_embed complex_ring (\m:1->num. qcoefficient (&1) g (m one))`;
    `laurent_embed complex_ring (\m:1->num. qcoefficient (&1) f (m one))`;
    `laurent_embed complex_ring (\m:1->num. qcoefficient (&1) g (m one))`]
   FIELD_DIV_ARITH) THEN ASM_SIMP_TAC[]]]]);;

(* Cross-multiplication for quotients in a field.                             *)

(* Cross-multiplication of fractions in a field.                             *)
let FIELD_DIV_EQ_CROSS = prove
 (`!(r:A ring) a b c d.
        field r /\ a IN ring_carrier r /\ b IN ring_carrier r /\
        c IN ring_carrier r /\ d IN ring_carrier r /\
        ~(b = ring_0 r) /\ ~(d = ring_0 r)
        ==> (ring_div r a b = ring_div r c d <=>
             ring_mul r a d = ring_mul r c b)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_THEN(MP_TAC o AP_TERM `\x. ring_mul (r:A ring) x (ring_mul r b d)`)
    THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_mul r (ring_div r a b) (ring_mul r b d) =
                  ring_mul r a (d:A) /\
                  ring_mul r (ring_div r c d) (ring_mul r b d) =
                  ring_mul r c (b:A)` (fun th -> REWRITE_TAC[th]) THEN
    FIELD_TAC;
    DISCH_TAC THEN
    SUBGOAL_THEN `ring_div r a b = ring_div r (ring_mul r a d)
                                     (ring_mul r (b:A) d) /\
                  ring_div r c d = ring_div r (ring_mul r c b)
                                     (ring_mul r (b:A) d)`
    (fun th -> REWRITE_TAC[th]) THENL
     [FIELD_TAC; ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN RING_TAC]]);;

(* The slash pull of a form ratio is well defined.                            *)

(* The slash by gm of a ratio of q-expansions of forms of equal weight does  *)
(* not depend on the representing pair.                                      *)
let FORM_RATIO_SLASH_WELLDEFINED =
  prove
 (`!G gm w w' f g f' g'.
     ring_mat2 (&1) (&1) (&0) (&1) IN G /\
         &0 < ring_matrix_det integer_ring gm /\
     (!k h. modular_form k G h ==> modular_form k G (modular_slash (&k) gm h))
         /\
     modular_form w G f /\ modular_form w G g /\
     modular_form w' G f' /\ modular_form w' G g' /\
     ~(!n. qcoefficient (&1) g n = Cx(&0)) /\
         ~(!n. qcoefficient (&1) g' n = Cx(&0)) /\
     ~(!n. qcoefficient (&1) (modular_slash (&w) gm g) n = Cx(&0)) /\
     ~(!n. qcoefficient (&1) (modular_slash (&w') gm g') n = Cx(&0)) /\
     ring_div (laurent_field complex_ring)
      (laurent_embed complex_ring (\m:1->num. qcoefficient (&1) f (m one)))
      (laurent_embed complex_ring (\m:1->num. qcoefficient (&1) g (m one))) =
     ring_div (laurent_field complex_ring)
      (laurent_embed complex_ring (\m:1->num. qcoefficient (&1) f' (m one)))
      (laurent_embed complex_ring (\m:1->num. qcoefficient (&1) g' (m one)))
     ==> ring_div (laurent_field complex_ring)
          (laurent_embed complex_ring
            (\m:1->num. qcoefficient (&1) (modular_slash (&w) gm f) (m one)))
          (laurent_embed complex_ring
            (\m:1->num. qcoefficient (&1) (modular_slash (&w) gm g) (m one))) =
         ring_div (laurent_field complex_ring)
          (laurent_embed complex_ring
            (\m:1->num. qcoefficient (&1) (modular_slash (&w') gm f') (m one)))
          (laurent_embed complex_ring
            (\m:1->num. qcoefficient (&1) (modular_slash (&w') gm g')
             (m one)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(laurent_field complex_ring)` ASSUME_TAC THENL
   [MESON_TAC[LAURENT_FIELD; FIELD_COMPLEX_RING]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a:(1->num)->complex. a IN ring_carrier(powser_ring complex_ring (:1))`
  ASSUME_TAC THENL
   [REWRITE_TAC[POWSER_RING; IN_ELIM_THM; SUBSET_UNIV; ring_powerseries;
                COMPLEX_RING_CLAUSES; IN_UNIV; INFINITE;
                    FINITE_MONOMIAL_VARS_1];
    ALL_TAC] THEN
  MP_TAC(CONJUNCT2(MATCH_MP LAURENT_FIELD FIELD_COMPLEX_RING)) THEN
  REWRITE_TAC[ring_monomorphism; ring_homomorphism; SUBSET; FORALL_IN_IMAGE;
    ASSUME `!a:(1->num)->complex.
              a IN ring_carrier(powser_ring complex_ring (:1))`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `!h. laurent_embed complex_ring
                      (\m:1->num. qcoefficient (&1) h (m one)) IN
                    ring_carrier(laurent_field complex_ring)`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `qexp1 f /\ qexp1 g /\ qexp1 f' /\ qexp1 g' /\
                qexp1 (modular_slash (&w) gm f) /\
                    qexp1 (modular_slash (&w) gm g) /\
                qexp1 (modular_slash (&w') gm f') /\
                    qexp1 (modular_slash (&w') gm g')`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC QEXP1_MODULAR_FORM_TPOW THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM LAURENT_EMBED_QCOEFF_EQ_0]) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
     can (find_term ((=)
         `ring_div:(((1->num)->complex)#((1->num)->complex)->bool)ring->(((1->
         num)->complex)#((1->num)->complex)->bool)->(((1->num)->complex)#((1->
         num)->complex)->bool)->(((1->num)->complex)#((1->num)->complex)->
         bool)`)) (concl th))) THEN
  ASM_SIMP_TAC[FIELD_DIV_EQ_CROSS] THEN
  ASM_SIMP_TAC[GSYM QEXP1_LAURENT_SERIES_MUL] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o check (is_imp o snd o strip_forall o concl) o
    check (fun th -> can (find_term ((=) `laurent_embed complex_ring`)) (concl
        th) &&
                     length(fst(strip_forall(concl th))) = 2)) THEN
  DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o MATCH_MP th)) THEN
  REWRITE_TAC[FUN_EQ_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN `!z. z IN upper_halfplane
      ==> f z * g' z = f' z * (g:complex->complex) z`
  ASSUME_TAC THENL
   [MATCH_MP_TAC QEXP1_UHP_EQ THEN ASM_SIMP_TAC[QEXP1_MUL] THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(\v:1. n:num)`) THEN
    ASM_SIMP_TAC[QEXP1_MUL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[FIELD_DIV_EQ_CROSS] THEN
  ASM_SIMP_TAC[GSYM QEXP1_LAURENT_SERIES_MUL] THEN
  GEN_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  GEN_TAC THEN AP_THM_TAC THEN
  MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN REWRITE_TAC[MODULAR_SLASH_NUM] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `fractional_linear gm z`) THEN
  ASM_SIMP_TAC[FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE] THEN
  CONV_TAC COMPLEX_RING);;

(* Slashing keeps a nonzero q-expansion nonzero.                              *)

(* Slashing a form with a nonzero q-expansion by a matrix of SL2(Z)        *)
(* gives a nonzero q-expansion when the slash is again a form.             *)
let FORM_SLASH_QCOEFF_NONZERO = prove
 (`!G k gm (h:complex->complex).
     ring_mat2 (&1) (&1) (&0) (&1) IN G /\ gm IN group_carrier modular_group /\
     modular_form k G h /\ modular_form k G (modular_slash (&k) gm h) /\
     ~(!n. qcoefficient (&1) h n = Cx(&0))
     ==> ~(!n. qcoefficient (&1) (modular_slash (&k) gm h) n = Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  UNDISCH_TAC `~(!n. qcoefficient (&1) (h:complex->complex) n = Cx(&0))` THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `!z. z IN upper_halfplane
      ==> modular_slash (&k) gm (h:complex->complex) z = Cx(&0)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
           [`modular_slash (&k) gm (h:complex->complex)`; `\z:complex. Cx(&0)`]
      QEXP1_UHP_EQ) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC QEXP1_MODULAR_FORM_TPOW THEN
      MAP_EVERY EXISTS_TAC [`k:num`; `G:mat2->bool`] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC QEXP1_MODULAR_FORM_TPOW THEN
      MAP_EVERY EXISTS_TAC [`0`; `G:mat2->bool`] THEN
      ASM_REWRITE_TAC[MODULAR_FORM_CONST];
      SIMP_TAC[QCOEFF_CONST; REAL_LT_01; FUN_EQ_THM] THEN
      ASM_REWRITE_TAC[COND_ID]];
    ALL_TAC] THEN
  SUBGOAL_THEN `qcoefficient (&1) (h:complex->complex) =
      qcoefficient (&1) (\z. Cx(&0))`
  MP_TAC THENL
   [MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:num`; `gm:mat2`; `h:complex->complex`; `z:complex`]
      SLASH_SLASH_ADJ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[MODULAR_SLASH_NUM] THEN
    SUBGOAL_THEN `fractional_linear (mat2_adj gm) z IN
        upper_halfplane` ASSUME_TAC THENL
     [MATCH_MP_TAC FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE THEN
      ASM_SIMP_TAC[MAT2_DET_ADJ; SL2Z_DET_POS];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `fractional_linear (mat2_adj gm) z`) THEN
    ASM_REWRITE_TAC[MODULAR_SLASH_NUM] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[COMPLEX_MUL_RZERO];
    SIMP_TAC[QCOEFF_CONST; REAL_LT_01; FUN_EQ_THM; COND_ID]]);;

(* Existence of the slash pull on form ratios.                                *)

(* A map on ratios of width-1 q-expansions of forms for G that sends E f   *)
(* / E g to E(f|gm) / E(g|gm) for every representing pair.                 *)
let FORM_RATIO_SLASH_PULL_EXISTS = prove
 (`!G gm. ring_mat2 (&1) (&1) (&0) (&1) IN G /\
  gm IN group_carrier modular_group /\
          (!k h. modular_form k G h
           ==> modular_form k G (modular_slash (&k) gm h))
          ==> ?p. !w f g.
                modular_form w G f /\ modular_form w G g /\
                ~(!n. qcoefficient (&1) g n = Cx(&0))
                ==> p (ring_div (laurent_field complex_ring)
                        (laurent_embed complex_ring
                          (\m:1->num. qcoefficient (&1) f (m one)))
                        (laurent_embed complex_ring
                          (\m:1->num. qcoefficient (&1) g (m one)))) =
                    ring_div (laurent_field complex_ring)
                     (laurent_embed complex_ring
                       (\m:1->num. qcoefficient (&1) (modular_slash (&w) gm f)
                        (m one)))
                     (laurent_embed complex_ring
                       (\m:1->num. qcoefficient (&1) (modular_slash (&w) gm g)
                        (m one)))`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `\x. @y. ?w (f:complex->complex) (g:complex->complex).
              modular_form w G f /\ modular_form w G g /\
              ~(!n. qcoefficient (&1) g n = Cx(&0)) /\
              x = ring_div (laurent_field complex_ring)
                   (laurent_embed complex_ring
                     (\m:1->num. qcoefficient (&1) f (m one)))
                   (laurent_embed complex_ring
                     (\m:1->num. qcoefficient (&1) g (m one))) /\
              y = ring_div (laurent_field complex_ring)
                   (laurent_embed complex_ring
                     (\m:1->num. qcoefficient (&1) (modular_slash (&w) gm f)
                      (m one)))
                   (laurent_embed complex_ring
                     (\m:1->num. qcoefficient (&1) (modular_slash (&w) gm g)
                      (m one)))` THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN MATCH_MP_TAC SELECT_UNIQUE THEN
  X_GEN_TAC `y:(((1->num)->complex)#((1->num)->complex)->bool)` THEN
  REWRITE_TAC[] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `w':num` (X_CHOOSE_THEN `f':complex->complex`
      (X_CHOOSE_THEN `g':complex->complex` STRIP_ASSUME_TAC))) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FORM_RATIO_SLASH_WELLDEFINED THEN
    EXISTS_TAC `G:mat2->bool` THEN ASM_SIMP_TAC[SL2Z_DET_POS] THEN
    CONJ_TAC THEN MATCH_MP_TAC FORM_SLASH_QCOEFF_NONZERO THEN
    EXISTS_TAC `G:mat2->bool` THEN ASM_SIMP_TAC[];
    DISCH_TAC THEN MAP_EVERY EXISTS_TAC
     [`w:num`; `f:complex->complex`; `g:complex->complex`] THEN
    ASM_REWRITE_TAC[]]);;

(* Width-1 q-expansion series lie in the complex Laurent field.               *)

(* Width-1 q-expansions embed into the complex Laurent field.              *)
let LAURENT_EMBED_QCOEFF_IN = prove
 (`!h:complex->complex.
     laurent_embed complex_ring (\m:1->num. qcoefficient (&1) h (m one)) IN
     ring_carrier(laurent_field complex_ring)`,
  GEN_TAC THEN
  MP_TAC(CONJUNCT1(CONJUNCT2(MATCH_MP LRE_EMBED_HOM FIELD_COMPLEX_RING))) THEN
  REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[POWSER_RING; IN_ELIM_THM; SUBSET_UNIV; ring_powerseries;
              COMPLEX_RING_CLAUSES; IN_UNIV; INFINITE;
              FINITE_MONOMIAL_VARS_1]);;

(* Sums and products of form ratios as cross ratios.                          *)

(* Sums and products of ratios of width-1 q-expansions are ratios of       *)
(* the cross terms.                                                        *)
let QEXP1_RATIO_ADD_MUL = prove
 (`!f g f' g':complex->complex.
     qexp1 f /\ qexp1 g /\ qexp1 f' /\ qexp1 g' /\
     ~(!n. qcoefficient (&1) g n = Cx(&0)) /\
         ~(!n. qcoefficient (&1) g' n = Cx(&0))
     ==> ~(!n. qcoefficient (&1) (\z. g z * g' z) n = Cx(&0)) /\
         ring_add (laurent_field complex_ring)
          (ring_div (laurent_field complex_ring)
            (laurent_embed complex_ring
             (\m:1->num. qcoefficient (&1) f (m one)))
            (laurent_embed complex_ring
             (\m:1->num. qcoefficient (&1) g (m one))))
          (ring_div (laurent_field complex_ring)
            (laurent_embed complex_ring
             (\m:1->num. qcoefficient (&1) f' (m one)))
            (laurent_embed complex_ring
              (\m:1->num. qcoefficient (&1) g' (m one)))) =
         ring_div (laurent_field complex_ring)
          (laurent_embed complex_ring
            (\m:1->num. qcoefficient (&1) (\z. f z * g' z + f' z * g z)
             (m one)))
          (laurent_embed complex_ring
            (\m:1->num. qcoefficient (&1) (\z. g z * g' z) (m one))) /\
         ring_mul (laurent_field complex_ring)
          (ring_div (laurent_field complex_ring)
            (laurent_embed complex_ring
             (\m:1->num. qcoefficient (&1) f (m one)))
            (laurent_embed complex_ring
             (\m:1->num. qcoefficient (&1) g (m one))))
          (ring_div (laurent_field complex_ring)
            (laurent_embed complex_ring
             (\m:1->num. qcoefficient (&1) f' (m one)))
            (laurent_embed complex_ring
              (\m:1->num. qcoefficient (&1) g' (m one)))) =
         ring_div (laurent_field complex_ring)
          (laurent_embed complex_ring
            (\m:1->num. qcoefficient (&1) (\z. f z * f' z) (m one)))
          (laurent_embed complex_ring
            (\m:1->num. qcoefficient (&1) (\z. g z * g' z) (m one)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(laurent_field complex_ring)` ASSUME_TAC THENL
   [MESON_TAC[LAURENT_FIELD; FIELD_COMPLEX_RING]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM LAURENT_EMBED_QCOEFF_EQ_0]) THEN
  REWRITE_TAC[GSYM LAURENT_EMBED_QCOEFF_EQ_0] THEN
  ASM_SIMP_TAC[QEXP1_LAURENT_SERIES_MUL; QEXP1_MUL;
               CONJUNCT1 LAURENT_EMBED_QCOEFF_ADD_CONST] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [ASM_MESON_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                  LAURENT_EMBED_QCOEFF_IN];
    DISCH_TAC THEN ASM_SIMP_TAC[FIELD_DIV_ARITH; LAURENT_EMBED_QCOEFF_IN]]);;

(* The slash pull is a ring map on the ratio field fixing the constants.      *)

(* The slash pull on the ratio field of G (any map with the ratio          *)
(* formula) preserves the field, sums, products and constants.             *)
let FORM_RATIO_SLASH_PULL_HOM = prove
 (`!G gm p s.
     ring_mat2 (&1) (&1) (&0) (&1) IN G /\ gm IN group_carrier modular_group /\
     (!k h. modular_form k G h ==> modular_form k G (modular_slash (&k) gm h))
         /\
     (!w f g. modular_form w G f /\ modular_form w G g /\
              ~(!n. qcoefficient (&1) g n = Cx(&0))
              ==> p (ring_div (laurent_field complex_ring)
                      (laurent_embed complex_ring
                        (\m:1->num. qcoefficient (&1) f (m one)))
                      (laurent_embed complex_ring
                        (\m:1->num. qcoefficient (&1) g (m one)))) =
                  ring_div (laurent_field complex_ring)
                   (laurent_embed complex_ring
                     (\m:1->num. qcoefficient (&1) (modular_slash (&w) gm f)
                      (m one)))
                   (laurent_embed complex_ring
                     (\m:1->num. qcoefficient (&1) (modular_slash (&w) gm g)
                      (m one)))) /\
     s = {x | ?k f g. modular_form k G f /\ modular_form k G g /\
                      ~(!n. qcoefficient (&1) g n = Cx(&0)) /\
                      x = ring_div (laurent_field complex_ring)
                           (laurent_embed complex_ring
                             (\m:1->num. qcoefficient (&1) f (m one)))
                           (laurent_embed complex_ring
                             (\m:1->num. qcoefficient (&1) g (m one)))}
     ==> (!x. x IN s ==> p x IN s) /\
         (!x y. x IN s /\ y IN s
                ==> p(ring_add (laurent_field complex_ring) x y) =
                    ring_add (laurent_field complex_ring) (p x) (p y) /\
                    p(ring_mul (laurent_field complex_ring) x y) =
                    ring_mul (laurent_field complex_ring) (p x) (p y)) /\
         (!c. p(laurent_const complex_ring c) = laurent_const complex_ring c)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "pf")
     SUBST1_TAC)))) THEN
  SUBGOAL_THEN `field(laurent_field complex_ring)` ASSUME_TAC THENL
   [MESON_TAC[LAURENT_FIELD; FIELD_COMPLEX_RING]; ALL_TAC] THEN
  SUBGOAL_THEN `!k (f:complex->complex). modular_form k G f ==> qexp1 f`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC QEXP1_MODULAR_FORM_TPOW THEN
    MAP_EVERY EXISTS_TAC [`k:num`; `G:mat2->bool`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k (h:complex->complex). modular_form k G h /\
      ~(!n. qcoefficient (&1) h n = Cx(&0))
      ==> ~(!n. qcoefficient (&1) (modular_slash (&k) gm h) n = Cx(&0))`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC FORM_SLASH_QCOEFF_NONZERO THEN
    EXISTS_TAC `G:mat2->bool` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN GEN_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `k:num` (X_CHOOSE_THEN `f:complex->complex`
      (X_CHOOSE_THEN `g:complex->complex` STRIP_ASSUME_TAC))) THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (is_var o lhs o concl)) THEN
    USE_THEN "pf" (MP_TAC o SPECL [`k:num`; `f:complex->complex`;
      `g:complex->complex`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`k:num`; `modular_slash (&k) gm (f:complex->complex)`;
      `modular_slash (&k) gm (g:complex->complex)`] THEN
    ASM_SIMP_TAC[];
    REWRITE_TAC[IN_ELIM_THM] THEN REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `k:num` (X_CHOOSE_THEN `f:complex->complex`
       (X_CHOOSE_THEN `g:complex->complex` STRIP_ASSUME_TAC)))
     (X_CHOOSE_THEN `k':num` (X_CHOOSE_THEN `f':complex->complex`
       (X_CHOOSE_THEN `g':complex->complex` STRIP_ASSUME_TAC)))) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`f:complex->complex`; `g:complex->complex`;
                   `f':complex->complex`; `g':complex->complex`]
      QEXP1_RATIO_ADD_MUL) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `modular_form (k + k') G
        (\z. (f:complex->complex) z * (g':complex->complex) z +
             (f':complex->complex) z * (g:complex->complex) z) /\
      modular_form (k + k') G (\z. g z * g' z) /\
      modular_form (k + k') G (\z. f z * f' z)`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC MODULAR_FORM_ADD THEN CONJ_TAC THENL
         [ALL_TAC; ONCE_REWRITE_TAC[ADD_SYM]] THEN
        MATCH_MP_TAC MODULAR_FORM_PRODUCT THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC MODULAR_FORM_PRODUCT THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC MODULAR_FORM_PRODUCT THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    USE_THEN "pf" (fun th ->
      MAP_EVERY (fun t -> MP_TAC(SPECL t th) THEN ANTS_TAC THENL
        [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC])
       [[`k:num`; `f:complex->complex`; `g:complex->complex`];
        [`k':num`; `f':complex->complex`; `g':complex->complex`];
        [`k + k':num`;
         `\z. (f:complex->complex) z * (g':complex->complex) z +
              (f':complex->complex) z * (g:complex->complex) z`;
         `\z. (g:complex->complex) z * (g':complex->complex) z`];
        [`k + k':num`; `\z. (f:complex->complex) z * (f':complex->complex) z`;
         `\z. (g:complex->complex) z * (g':complex->complex) z`]]) THEN
    SUBGOAL_THEN
     `modular_slash (&(k + k')) gm
         (\z. (f:complex->complex) z * (g':complex->complex) z +
                              (f':complex->complex) z * (g:complex->complex) z)
                                  =
      (\z. modular_slash (&k) gm f z * modular_slash (&k') gm g' z +
           modular_slash (&k') gm f' z * modular_slash (&k) gm g z) /\
      modular_slash (&(k + k')) gm (\z. g z * g' z) =
      (\z. modular_slash (&k) gm g z * modular_slash (&k') gm g' z) /\
      modular_slash (&(k + k')) gm (\z. f z * f' z) =
      (\z. modular_slash (&k) gm f z * modular_slash (&k') gm f' z)`
    (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN REPEAT CONJ_TAC THEN GEN_TAC THEN
      REWRITE_TAC[MODULAR_SLASH_NUM; COMPLEX_POW_ADD; COMPLEX_INV_MUL] THEN
      CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`modular_slash (&k) gm (f:complex->complex)`;
                   `modular_slash (&k) gm (g:complex->complex)`;
                   `modular_slash (&k') gm (f':complex->complex)`;
                   `modular_slash (&k') gm (g':complex->complex)`]
      QEXP1_RATIO_ADD_MUL) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; SIMP_TAC[]];
    GEN_TAC THEN
    SUBGOAL_THEN
     `laurent_const complex_ring c =
      ring_div (laurent_field complex_ring)
       (laurent_embed complex_ring
        (\m:1->num. qcoefficient (&1) (\z. c) (m one)))
       (laurent_embed complex_ring
         (\m:1->num. qcoefficient (&1) (\z. Cx(&1)) (m one)))`
    SUBST1_TAC THENL
     [REWRITE_TAC[CONJUNCT2 LAURENT_EMBED_QCOEFF_ADD_CONST] THEN
      MP_TAC(ISPEC `complex_ring` LAURENT_CONST_1) THEN
      REWRITE_TAC[FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES] THEN
      DISCH_THEN SUBST1_TAC THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC RING_DIV_1 THEN
      MESON_TAC[LAURENT_EMBED_QCOEFF_IN; LAURENT_EMBED_QCOEFF_ADD_CONST];
      ALL_TAC] THEN
    USE_THEN "pf" (MP_TAC o SPECL [`0`; `\z:complex. (c:complex)`;
      `\z:complex. Cx(&1)`]) THEN
    REWRITE_TAC[MODULAR_FORM_CONST] THEN ANTS_TAC THENL
     [DISCH_THEN(MP_TAC o SPEC `0`) THEN
      SIMP_TAC[QCOEFF_CONST; REAL_LT_01] THEN CONV_TAC COMPLEX_RING;
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[MODULAR_SLASH_NUM; complex_pow; COMPLEX_INV_1; COMPLEX_MUL_LID;
                ETA_AX] THEN
    REWRITE_TAC[CONJUNCT2 LAURENT_EMBED_QCOEFF_ADD_CONST] THEN
    MP_TAC(ISPEC `complex_ring` LAURENT_CONST_1) THEN
    REWRITE_TAC[FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES] THEN
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC RING_DIV_1 THEN
    MESON_TAC[LAURENT_EMBED_QCOEFF_IN; LAURENT_EMBED_QCOEFF_ADD_CONST]]);;

(* The slash pull respects negation and inverses.                             *)

(* The slash pull on the ratio field of G also commutes with negation      *)
(* and inversion.                                                          *)
let FORM_RATIO_SLASH_PULL_NEG_INV = prove
 (`!G gm p s.
     ring_mat2 (&1) (&1) (&0) (&1) IN G /\ gm IN group_carrier modular_group /\
     (!k h. modular_form k G h ==> modular_form k G (modular_slash (&k) gm h))
         /\
     (!w f g. modular_form w G f /\ modular_form w G g /\
              ~(!n. qcoefficient (&1) g n = Cx(&0))
              ==> p (ring_div (laurent_field complex_ring)
                      (laurent_embed complex_ring
                        (\m:1->num. qcoefficient (&1) f (m one)))
                      (laurent_embed complex_ring
                        (\m:1->num. qcoefficient (&1) g (m one)))) =
                  ring_div (laurent_field complex_ring)
                   (laurent_embed complex_ring
                     (\m:1->num. qcoefficient (&1) (modular_slash (&w) gm f)
                      (m one)))
                   (laurent_embed complex_ring
                     (\m:1->num. qcoefficient (&1) (modular_slash (&w) gm g)
                      (m one)))) /\
     s = {x | ?k f g. modular_form k G f /\ modular_form k G g /\
                      ~(!n. qcoefficient (&1) g n = Cx(&0)) /\
                      x = ring_div (laurent_field complex_ring)
                           (laurent_embed complex_ring
                             (\m:1->num. qcoefficient (&1) f (m one)))
                           (laurent_embed complex_ring
                             (\m:1->num. qcoefficient (&1) g (m one)))}
     ==> !x. x IN s
             ==> p(ring_neg (laurent_field complex_ring) x) =
                 ring_neg (laurent_field complex_ring) (p x) /\
                 p(ring_inv (laurent_field complex_ring) x) =
                 ring_inv (laurent_field complex_ring) (p x)`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    MP_TAC(MATCH_MP FORM_RATIO_SLASH_PULL_HOM th) THEN
    STRIP_ASSUME_TAC th) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "mem")
    (CONJUNCTS_THEN2 (LABEL_TAC "am") (LABEL_TAC "cst"))) THEN
  MP_TAC(ISPECL [`G:mat2->bool`;
    `s:(((1->num)->complex)#((1->num)->complex)->bool)->bool`]
    FORM_RATIOS_C_SUBFIELD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `field(laurent_field complex_ring)` ASSUME_TAC THENL
   [MESON_TAC[LAURENT_FIELD; FIELD_COMPLEX_RING]; ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    if can (find_term (fun t -> try fst(dest_const t) = "subfield_of"
                                with Failure _ -> false)) (concl th)
    then STRIP_ASSUME_TAC(REWRITE_RULE[subfield_of; subring_of; SUBSET] th)
    else NO_TAC) THEN
  SUBGOAL_THEN `p(ring_0(laurent_field complex_ring)) =
                ring_0(laurent_field complex_ring)` ASSUME_TAC THENL
   [MP_TAC(ISPEC `complex_ring` LAURENT_CONST) THEN
    REWRITE_TAC[FIELD_COMPLEX_RING] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_0 o CONJUNCT1) THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "cst" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN `p(ring_1(laurent_field complex_ring)) =
                ring_1(laurent_field complex_ring)` ASSUME_TAC THENL
   [MP_TAC(ISPEC `complex_ring` LAURENT_CONST_1) THEN
    REWRITE_TAC[FIELD_COMPLEX_RING] THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "cst" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  X_GEN_TAC `x:(((1->num)->complex)#((1->num)->complex)->bool)` THEN
  DISCH_TAC THEN CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`laurent_field complex_ring`;
      `(p:(((1->num)->complex)#((1->num)->complex)->bool)->
          (((1->num)->complex)#((1->num)->complex)->bool)) x`;
      `(p:(((1->num)->complex)#((1->num)->complex)->bool)->
          (((1->num)->complex)#((1->num)->complex)->bool))
        (ring_neg (laurent_field complex_ring) x)`] RING_ADD_EQ_0) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    USE_THEN "am" (MP_TAC o SPECL
     [`x:(((1->num)->complex)#((1->num)->complex)->bool)`;
      `ring_neg (laurent_field complex_ring)
        (x:(((1->num)->complex)#((1->num)->complex)->bool))`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
    SUBGOAL_THEN `ring_add (laurent_field complex_ring) x
                   (ring_neg (laurent_field complex_ring) x) =
                  ring_0 (laurent_field complex_ring)` SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_ADD_RNEG]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
    ASM_CASES_TAC `x = ring_0(laurent_field complex_ring)` THEN
    ASM_REWRITE_TAC[RING_INV_0] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_RINV_UNIQUE THEN
    ASM_SIMP_TAC[IN_SUBFIELD_INV] THEN
    USE_THEN "am" (MP_TAC o SPECL
     [`x:(((1->num)->complex)#((1->num)->complex)->bool)`;
      `ring_inv (laurent_field complex_ring)
        (x:(((1->num)->complex)#((1->num)->complex)->bool))`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[IN_SUBFIELD_INV];
                    DISCH_THEN(MP_TAC o CONJUNCT2)] THEN
    SUBGOAL_THEN `ring_mul (laurent_field complex_ring) x
                   (ring_inv (laurent_field complex_ring) x) =
                  ring_1 (laurent_field complex_ring)` SUBST1_TAC THENL
     [ASM_SIMP_TAC[FIELD_MUL_RINV]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM)]);;

(* The complex integral series of an integral q-expansion.                    *)

(* An integral q-expansion as a complex Laurent series.                   *)
let INT_SERIES_C_COMPLEX_OF_INTEGRAL_QEXP = prove
 (`!(f:complex->complex) p.
     is_integral_qexp f p
     ==> int_series_c complex_ring p =
         laurent_embed complex_ring (\m:1->num. qcoefficient (&1) f (m one))`,
  REWRITE_TAC[IS_INTEGRAL_QEXP; INT_SERIES_C] THEN REPEAT STRIP_TAC THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `m:1->num` THEN
  ASM_REWRITE_TAC[COMPLEX_RING_OF_INT] THEN
  REPLICATE_TAC 3 AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; FORALL_ONE_THM]);;

(* The Cx coefficient map on ratios of integral series.                       *)

(* The complex coefficient map sends a ratio of integral                   *)
(* q-expansions to the ratio of the complex q-expansions.                  *)
let LAURENT_COEFFMAP_CX_INTEGRAL_RATIO =
  (* local copy of RING_HOMOMORPHISM_RATIONAL_COMPLEX_CX, *)
  (* FLT/modcurve_unitseries.ml *)
  let cxhom = prove
   (`ring_homomorphism(rational_field,complex_ring) Cx`,
    REWRITE_TAC[ring_homomorphism; RATIONAL_FIELD_CLAUSES;
                COMPLEX_RING_CLAUSES; SUBSET; IN_UNIV;
                CX_NEG; CX_ADD; CX_MUL]) in
  prove
 (`!(f:complex->complex) (g:complex->complex) pf pg.
     is_integral_qexp f pf /\ is_integral_qexp g pg /\
     ~(int_series_c rational_field pg = ring_0 (laurent_field rational_field))
     ==> ~(!n. qcoefficient (&1) g n = Cx(&0)) /\
         laurent_coeffmap (rational_field,complex_ring) Cx
          (ring_div (laurent_field rational_field)
            (int_series_c rational_field pf)
            (int_series_c rational_field pg)) =
         ring_div (laurent_field complex_ring)
          (laurent_embed complex_ring (\m:1->num. qcoefficient (&1) f (m one)))
          (laurent_embed complex_ring
           (\m:1->num. qcoefficient (&1) g (m one)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!p:(1->num)->int. int_series_c rational_field p IN
                  ring_carrier(laurent_field rational_field)` ASSUME_TAC THENL
   [GEN_TAC THEN MP_TAC(ISPEC `rational_field` RING_HOMOMORPHISM_INT_SERIES_C)
    THEN REWRITE_TAC[FIELD_RATIONAL_FIELD; ring_homomorphism; SUBSET;
                     FORALL_IN_IMAGE] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[POWSER_RING; IN_ELIM_THM; SUBSET_UNIV; ring_powerseries;
                INTEGER_RING; IN_UNIV; INFINITE;
                FINITE_MONOMIAL_VARS_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rational_field`; `complex_ring`; `Cx`]
    RING_HOMOMORPHISM_LAURENT_COEFFMAP) THEN
  REWRITE_TAC[FIELD_RATIONAL_FIELD; FIELD_COMPLEX_RING; cxhom] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!p. laurent_coeffmap (rational_field,complex_ring) Cx
          (int_series_c rational_field p) = int_series_c complex_ring p`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC LAURENT_COEFFMAP_INT_SERIES_C THEN
    REWRITE_TAC[FIELD_RATIONAL_FIELD; FIELD_COMPLEX_RING; cxhom];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `int_series_c complex_ring pf =
      laurent_embed complex_ring (\m:1->num. qcoefficient (&1) f (m one)) /\
    int_series_c complex_ring pg =
      laurent_embed complex_ring (\m:1->num. qcoefficient (&1) g (m one))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC INT_SERIES_C_COMPLEX_OF_INTEGRAL_QEXP THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(laurent_embed complex_ring (\m:1->num. qcoefficient (&1) g (m one)) =
      ring_0 (laurent_field complex_ring))` ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN DISCH_TAC THEN
    UNDISCH_TAC `~(int_series_c rational_field pg =
                   ring_0 (laurent_field rational_field))` THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`rational_field`; `complex_ring`; `Cx`]
      LAURENT_COEFFMAP_INJECTIVE) THEN
    REWRITE_TAC[FIELD_RATIONAL_FIELD; FIELD_COMPLEX_RING; cxhom] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[RING_0] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_0];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[GSYM LAURENT_EMBED_QCOEFF_EQ_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`laurent_field rational_field`; `laurent_field complex_ring`;
                 `laurent_coeffmap (rational_field,complex_ring) Cx`]
    FIELD_HOMOMORPHISM_DIV) THEN
  ASM_SIMP_TAC[LAURENT_FIELD; FIELD_RATIONAL_FIELD]);;

(* The Cx coefficient map sends the rational q-expansion function field into  *)
(* the ratio field.                                                           *)

(* The complex coefficient map sends the rational q-expansion field of G *)
(* into the field of ratios of complex q-expansions of forms. *)
let QEXP_FUNCTION_FIELD_C_COEFFMAP_CX_RATIO =
  (* local copy of RING_HOMOMORPHISM_RATIONAL_COMPLEX_CX, *)
  (* FLT/modcurve_unitseries.ml *)
  let cxhom = prove
   (`ring_homomorphism(rational_field,complex_ring) Cx`,
    REWRITE_TAC[ring_homomorphism; RATIONAL_FIELD_CLAUSES;
                COMPLEX_RING_CLAUSES; SUBSET; IN_UNIV;
                CX_NEG; CX_ADD; CX_MUL]) in
  prove
 (`!G s x.
     (ring_mat2 (&1) (&1) (&0) (&1):mat2) IN G /\
     s = {x | ?k f g. modular_form k G f /\ modular_form k G g /\
                      ~(!n. qcoefficient (&1) g n = Cx(&0)) /\
                      x = ring_div (laurent_field complex_ring)
                           (laurent_embed complex_ring
                             (\m:1->num. qcoefficient (&1) f (m one)))
                           (laurent_embed complex_ring
                             (\m:1->num. qcoefficient (&1) g (m one)))} /\
     x IN ring_carrier(qexp_function_field_c rational_field G)
     ==> laurent_coeffmap (rational_field,complex_ring) Cx x IN s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:mat2->bool`;
    `s:(((1->num)->complex)#((1->num)->complex)->bool)->bool`]
    FORM_RATIOS_C_SUBFIELD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  FIRST_ASSUM(fun th ->
    if can (find_term (fun t -> try fst(dest_const t) = "subfield_of"
                                with Failure _ -> false)) (concl th)
    then STRIP_ASSUME_TAC(REWRITE_RULE[subfield_of; subring_of; SUBSET] th)
    else NO_TAC) THEN
  SUBGOAL_THEN `field(laurent_field rational_field)` ASSUME_TAC THENL
   [MESON_TAC[LAURENT_FIELD; FIELD_RATIONAL_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`rational_field`; `complex_ring`; `Cx`]
    RING_HOMOMORPHISM_LAURENT_COEFFMAP) THEN
  REWRITE_TAC[FIELD_RATIONAL_FIELD; FIELD_COMPLEX_RING; cxhom] THEN
  DISCH_TAC THEN
  MAP_EVERY (fun th -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP th))
   [RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1; RING_HOMOMORPHISM_NEG;
    RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_MUL] THEN
  MP_TAC(ISPECL [`laurent_field rational_field`; `laurent_field complex_ring`;
                 `laurent_coeffmap (rational_field,complex_ring) Cx`]
    FIELD_HOMOMORPHISM_INV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(qexp_function_field_c rational_field G) SUBSET
    {y | y IN ring_carrier(laurent_field rational_field) /\
         laurent_coeffmap (rational_field,complex_ring) Cx y IN s}`
  MP_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC
      `x:(((1->num)->real)#((1->num)->real)->bool)`) THEN
    REWRITE_TAC[ASSUME `(x:(((1->num)->real)#((1->num)->real)->bool)) IN
                 ring_carrier(qexp_function_field_c rational_field G)`] THEN
    SIMP_TAC[]] THEN
  REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN CONJ_TAC THENL
   [REWRITE_TAC[UNION_SUBSET] THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `c:real` THEN DISCH_TAC THEN
      MP_TAC(ISPEC `rational_field` LAURENT_CONST) THEN
      REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN STRIP_TAC THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`rational_field`; `complex_ring`; `Cx`; `c:real`]
        LAURENT_COEFFMAP_CONST) THEN
      REWRITE_TAC[FIELD_RATIONAL_FIELD; FIELD_COMPLEX_RING; cxhom;
                  ASSUME `c IN ring_carrier rational_field`] THEN
      DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[ASSUME `!c. laurent_const complex_ring c IN
        (s:(((1->num)->complex)#((1->num)->complex)->bool)->bool)`];
      REWRITE_TAC[SUBSET; INT_FORM_RATIOS_C; IN_ELIM_THM] THEN
      X_GEN_TAC `y:(((1->num)->real)#((1->num)->real)->bool)` THEN
      DISCH_THEN(X_CHOOSE_THEN `w:num` (X_CHOOSE_THEN `f:complex->complex`
        (X_CHOOSE_THEN `g:complex->complex` (X_CHOOSE_THEN
         `pf:(1->num)->int` (X_CHOOSE_THEN `pg:(1->num)->int`
          STRIP_ASSUME_TAC))))) THEN
      FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
        try fst(dest_var(lhs(concl th))) = "y" with Failure _ -> false)) THEN
      MP_TAC(ISPECL [`f:complex->complex`; `g:complex->complex`;
                     `pf:(1->num)->int`; `pg:(1->num)->int`]
        LAURENT_COEFFMAP_CX_INTEGRAL_RATIO) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_DIV THEN
        MP_TAC(ISPEC `rational_field` RING_HOMOMORPHISM_INT_SERIES_C) THEN
        REWRITE_TAC[FIELD_RATIONAL_FIELD; ring_homomorphism; SUBSET;
                    FORALL_IN_IMAGE] THEN
        DISCH_THEN(fun th -> CONJ_TAC THEN MATCH_MP_TAC(CONJUNCT1 th)) THEN
        REWRITE_TAC[POWSER_RING; IN_ELIM_THM; SUBSET_UNIV; ring_powerseries;
                    INTEGER_RING; IN_UNIV; INFINITE; FINITE_MONOMIAL_VARS_1];
        ASM_REWRITE_TAC[IN_ELIM_THM] THEN
        MAP_EVERY EXISTS_TAC
         [`w:num`; `f:complex->complex`; `g:complex->complex`] THEN
        ASM_REWRITE_TAC[]]];
    FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      try fst(dest_var(lhs(concl th))) = "s" with Failure _ -> false)) THEN
    MATCH_MP_TAC SUBFIELD_OF_FIELD_INV THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[subring_of; SUBSET; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[RING_0; RING_1; RING_NEG; RING_ADD; RING_MUL; RING_INV] THEN
    ASM_MESON_TAC[IN_SUBFIELD_INV]]);;

(* Integral form ratios lie in the q-expansion function field.                *)

(* The integral form ratios lie in the q-expansion field.                  *)
let QEXP_FUNCTION_FIELD_C_INT_FORM_RATIOS = prove
 (`!(k:A ring) G.
     field k
     ==> int_form_ratios_c k G SUBSET
         ring_carrier(qexp_function_field_c k G)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
  MATCH_MP_TAC SUBSET_TRANS THEN
  EXISTS_TAC `ring_carrier(laurent_field (k:A ring)) INTER
              (IMAGE (laurent_const k) (ring_carrier k) UNION
               int_form_ratios_c k G)` THEN
  REWRITE_TAC[SUBFIELD_GENERATED_SUBSET_CARRIER; SUBSET_INTER] THEN
  ASM_SIMP_TAC[INT_FORM_RATIOS_C_SUBSET_LAURENT] THEN SET_TAC[]);;

(* Rational slash on generators gives rational slash on the function field.   *)

(* When the slash pull maps the integral generators of the rational        *)
(* q-expansion field of G into its image under Cx, it maps the image of    *)
(* the whole field into that image.                                        *)
let QEXP_FUNCTION_FIELD_C_SLASH_PULL_RATIONAL =
  (* local copy of RING_HOMOMORPHISM_RATIONAL_COMPLEX_CX, *)
  (* FLT/modcurve_unitseries.ml *)
  let cxhom = prove
   (`ring_homomorphism(rational_field,complex_ring) Cx`,
    REWRITE_TAC[ring_homomorphism; RATIONAL_FIELD_CLAUSES;
                COMPLEX_RING_CLAUSES; SUBSET; IN_UNIV;
                CX_NEG; CX_ADD; CX_MUL]) in
  prove
 (`!G gm p s.
     ((ring_mat2 (&1) (&1) (&0) (&1):mat2) IN G /\
      gm IN group_carrier modular_group /\
     (!k h. modular_form k G h ==> modular_form k G (modular_slash (&k) gm h))
         /\
     (!w f g. modular_form w G f /\ modular_form w G g /\
              ~(!n. qcoefficient (&1) g n = Cx(&0))
              ==> p (ring_div (laurent_field complex_ring)
                      (laurent_embed complex_ring
                        (\m:1->num. qcoefficient (&1) f (m one)))
                      (laurent_embed complex_ring
                        (\m:1->num. qcoefficient (&1) g (m one)))) =
                  ring_div (laurent_field complex_ring)
                   (laurent_embed complex_ring
                     (\m:1->num. qcoefficient (&1) (modular_slash (&w) gm f)
                      (m one)))
                   (laurent_embed complex_ring
                     (\m:1->num. qcoefficient (&1) (modular_slash (&w) gm g)
                      (m one)))) /\
     s = {x | ?k f g. modular_form k G f /\ modular_form k G g /\
                      ~(!n. qcoefficient (&1) g n = Cx(&0)) /\
                      x = ring_div (laurent_field complex_ring)
                           (laurent_embed complex_ring
                             (\m:1->num. qcoefficient (&1) f (m one)))
                           (laurent_embed complex_ring
                             (\m:1->num. qcoefficient (&1) g (m one)))}) /\
     (!w f g pf pg.
        modular_form w G f /\ modular_form w G g /\
        is_integral_qexp f pf /\ is_integral_qexp g pg /\
        ~(int_series_c rational_field pg =
          ring_0 (laurent_field rational_field))
        ==> ?y. y IN ring_carrier(qexp_function_field_c rational_field G) /\
                laurent_coeffmap (rational_field,complex_ring) Cx y =
                ring_div (laurent_field complex_ring)
                 (laurent_embed complex_ring
                   (\m:1->num. qcoefficient (&1) (modular_slash (&w) gm f)
                    (m one)))
                 (laurent_embed complex_ring
                   (\m:1->num. qcoefficient (&1) (modular_slash (&w) gm g)
                    (m one))))
     ==> !x. x IN ring_carrier(qexp_function_field_c rational_field G)
             ==> ?y. y IN ring_carrier(qexp_function_field_c rational_field G)
                 /\
                     laurent_coeffmap (rational_field,complex_ring) Cx y =
                     p(laurent_coeffmap (rational_field,complex_ring) Cx x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (fun th -> LABEL_TAC "H" th THEN
    MP_TAC(MATCH_MP FORM_RATIO_SLASH_PULL_HOM th) THEN
    MP_TAC(MATCH_MP FORM_RATIO_SLASH_PULL_NEG_INV th)) (LABEL_TAC "rat")) THEN
  DISCH_THEN(LABEL_TAC "ni") THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "mem")
    (CONJUNCTS_THEN2 (LABEL_TAC "am") (LABEL_TAC "cst"))) THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier(qexp_function_field_c rational_field G)
        ==> laurent_coeffmap (rational_field,complex_ring) Cx x IN s`
  (LABEL_TAC "c7") THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_COEFFMAP_CX_RATIO THEN
    EXISTS_TAC `G:mat2->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "H" (LABEL_TAC "pf" o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o
    CONJUNCT2) THEN
  REMOVE_THEN "H" (K ALL_TAC) THEN
  SUBGOAL_THEN `field(laurent_field rational_field)` ASSUME_TAC THENL
   [MESON_TAC[LAURENT_FIELD; FIELD_RATIONAL_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`rational_field`; `complex_ring`; `Cx`]
    RING_HOMOMORPHISM_LAURENT_COEFFMAP) THEN
  REWRITE_TAC[FIELD_RATIONAL_FIELD; FIELD_COMPLEX_RING; cxhom] THEN
  DISCH_TAC THEN
  MAP_EVERY (fun th -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP th))
   [RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1; RING_HOMOMORPHISM_NEG;
    RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_MUL] THEN
  MP_TAC(ISPECL [`laurent_field rational_field`; `laurent_field complex_ring`;
                 `laurent_coeffmap (rational_field,complex_ring) Cx`]
    FIELD_HOMOMORPHISM_INV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN `ring_carrier(qexp_function_field_c rational_field G)
                subfield_of laurent_field rational_field` ASSUME_TAC THENL
   [REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
    MATCH_MP_TAC SUBFIELD_SUBFIELD_GENERATED THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[subfield_of; subring_of;
    SUBSET]) THEN
  SUBGOAL_THEN
   `ring_carrier(qexp_function_field_c rational_field G) SUBSET
    {x | x IN ring_carrier(qexp_function_field_c rational_field G) /\
         ?y. y IN ring_carrier(qexp_function_field_c rational_field G) /\
             laurent_coeffmap (rational_field,complex_ring) Cx y =
             p(laurent_coeffmap (rational_field,complex_ring) Cx x)}`
  MP_TAC THENL
   [ALL_TAC; REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[]] THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [QEXP_FUNCTION_FIELD_C] THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN CONJ_TAC THENL
  [REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
   CONJ_TAC THENL
    [X_GEN_TAC `c:real` THEN DISCH_TAC THEN
     MP_TAC(ISPEC `rational_field` LAURENT_CONST) THEN
     REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN STRIP_TAC THEN
     SUBGOAL_THEN `laurent_const rational_field c IN
                   ring_carrier(qexp_function_field_c rational_field G)`
     ASSUME_TAC THENL
      [REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
       MATCH_MP_TAC(REWRITE_RULE[SUBSET] SUBFIELD_GENERATED_SUBSET_CARRIER) THEN
       REWRITE_TAC[IN_INTER; IN_UNION; IN_IMAGE] THEN ASM_SIMP_TAC[] THEN
       DISJ1_TAC THEN EXISTS_TAC `c:real` THEN ASM_REWRITE_TAC[];
       ALL_TAC] THEN
     ASM_REWRITE_TAC[] THEN EXISTS_TAC `laurent_const rational_field c` THEN
     ASM_REWRITE_TAC[] THEN
     MP_TAC(ISPECL [`rational_field`; `complex_ring`; `Cx`; `c:real`]
       LAURENT_COEFFMAP_CONST) THEN
     REWRITE_TAC[FIELD_RATIONAL_FIELD; FIELD_COMPLEX_RING; cxhom;
                 ASSUME `c IN ring_carrier rational_field`] THEN
     DISCH_THEN SUBST1_TAC THEN USE_THEN "cst" (fun th -> REWRITE_TAC[th]);
     X_GEN_TAC `x:(((1->num)->real)#((1->num)->real)->bool)` THEN
     DISCH_TAC THEN CONJ_TAC THENL
      [MP_TAC(ISPECL [`rational_field`; `G:mat2->bool`]
         QEXP_FUNCTION_FIELD_C_INT_FORM_RATIOS) THEN
       REWRITE_TAC[FIELD_RATIONAL_FIELD; SUBSET] THEN
       DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
       ALL_TAC] THEN
     UNDISCH_TAC `x IN int_form_ratios_c rational_field G` THEN
     REWRITE_TAC[INT_FORM_RATIOS_C; IN_ELIM_THM] THEN
     DISCH_THEN(X_CHOOSE_THEN `w:num` (X_CHOOSE_THEN `f:complex->complex`
       (X_CHOOSE_THEN `g:complex->complex` (X_CHOOSE_THEN
        `pf:(1->num)->int` (X_CHOOSE_THEN `pg:(1->num)->int`
         STRIP_ASSUME_TAC))))) THEN
     FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
       try fst(dest_var(lhs(concl th))) = "x" with Failure _ -> false)) THEN
     MP_TAC(ISPECL [`f:complex->complex`; `g:complex->complex`;
                    `pf:(1->num)->int`; `pg:(1->num)->int`]
       LAURENT_COEFFMAP_CX_INTEGRAL_RATIO) THEN
     ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
     DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
     USE_THEN "pf" (MP_TAC o SPECL [`w:num`; `f:complex->complex`;
       `g:complex->complex`]) THEN
     ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
     USE_THEN "rat" (MP_TAC o SPECL [`w:num`; `f:complex->complex`;
       `g:complex->complex`; `pf:(1->num)->int`; `pg:(1->num)->int`]) THEN
     ANTS_TAC THENL [ASM_REWRITE_TAC[]; MESON_TAC[]]];
   SUBGOAL_THEN `p(ring_0(laurent_field complex_ring)) =
                 ring_0(laurent_field complex_ring) /\
                 p(ring_1(laurent_field complex_ring)) =
                 ring_1(laurent_field complex_ring)` STRIP_ASSUME_TAC THENL
    [MP_TAC(ISPEC `complex_ring` LAURENT_CONST) THEN
     REWRITE_TAC[FIELD_COMPLEX_RING] THEN
     DISCH_THEN(fun th -> MP_TAC(MATCH_MP RING_HOMOMORPHISM_0 (CONJUNCT1 th))
       THEN MP_TAC(MATCH_MP RING_HOMOMORPHISM_1 (CONJUNCT1 th))) THEN
     REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN
     REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
     USE_THEN "cst" (fun th -> REWRITE_TAC[th]);
     ALL_TAC] THEN
   MATCH_MP_TAC SUBFIELD_OF_FIELD_INV THEN
   CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
   REWRITE_TAC[subring_of; SUBSET; IN_ELIM_THM] THEN
   CONJ_TAC THENL [CONJ_TAC THENL [(REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);
       CONJ_TAC THENL [(CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
     EXISTS_TAC `ring_0(laurent_field rational_field)` THEN
     ASM_REWRITE_TAC[]); CONJ_TAC THENL [(CONJ_TAC THENL [ASM_REWRITE_TAC[];
         ALL_TAC] THEN
     EXISTS_TAC `ring_1(laurent_field rational_field)` THEN
     ASM_REWRITE_TAC[]); CONJ_TAC THENL [(X_GEN_TAC
         `x:(((1->num)->real)#((1->num)->real)->bool)` THEN
     DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN
       `z:(((1->num)->real)#((1->num)->real)->bool)` STRIP_ASSUME_TAC)) THEN
     CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
     EXISTS_TAC `ring_neg (laurent_field rational_field) z` THEN
     ASM_SIMP_TAC[]); CONJ_TAC THENL [(MAP_EVERY X_GEN_TAC
      [`x:(((1->num)->real)#((1->num)->real)->bool)`;
       `y:(((1->num)->real)#((1->num)->real)->bool)`] THEN
     DISCH_THEN(CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN
         `z1:(((1->num)->real)#((1->num)->real)->bool)` STRIP_ASSUME_TAC))
       (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN
         `z2:(((1->num)->real)#((1->num)->real)->bool)` STRIP_ASSUME_TAC)))
     THEN CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
     EXISTS_TAC `ring_add (laurent_field rational_field) z1 z2` THEN
     ASM_SIMP_TAC[]); (MAP_EVERY X_GEN_TAC
      [`x:(((1->num)->real)#((1->num)->real)->bool)`;
       `y:(((1->num)->real)#((1->num)->real)->bool)`] THEN
     DISCH_THEN(CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN
         `z1:(((1->num)->real)#((1->num)->real)->bool)` STRIP_ASSUME_TAC))
       (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN
         `z2:(((1->num)->real)#((1->num)->real)->bool)` STRIP_ASSUME_TAC)))
     THEN CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
     EXISTS_TAC `ring_mul (laurent_field rational_field) z1 z2` THEN
     ASM_SIMP_TAC[])]]]]]; (X_GEN_TAC
         `x:(((1->num)->real)#((1->num)->real)->bool)` THEN
     DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN
       `z:(((1->num)->real)#((1->num)->real)->bool)` STRIP_ASSUME_TAC)) THEN
     CONJ_TAC THENL [ASM_SMT_TAC[IN_SUBFIELD_INV]; ALL_TAC] THEN
     EXISTS_TAC `ring_inv (laurent_field rational_field) z` THEN
     ASM_SIMP_TAC[IN_SUBFIELD_INV])]]);;

(* The slash endomorphism of the rational q-expansion function field.         *)

(* The slash pull descends to a ring endomorphism of the rational *)
(* q-expansion field of G (identity off the field). *)
let QEXP_FUNCTION_FIELD_C_SLASH_PULL_HOM =
  (* local copy of RING_HOMOMORPHISM_RATIONAL_COMPLEX_CX, *)
  (* FLT/modcurve_unitseries.ml *)
  let cxhom = prove
   (`ring_homomorphism(rational_field,complex_ring) Cx`,
    REWRITE_TAC[ring_homomorphism; RATIONAL_FIELD_CLAUSES;
                COMPLEX_RING_CLAUSES; SUBSET; IN_UNIV;
                CX_NEG; CX_ADD; CX_MUL]) in
  prove
 (`!G gm p s.
     ((ring_mat2 (&1) (&1) (&0) (&1):mat2) IN G /\
      gm IN group_carrier modular_group /\
     (!k h. modular_form k G h ==> modular_form k G (modular_slash (&k) gm h))
         /\
     (!w f g. modular_form w G f /\ modular_form w G g /\
              ~(!n. qcoefficient (&1) g n = Cx(&0))
              ==> p (ring_div (laurent_field complex_ring)
                      (laurent_embed complex_ring
                        (\m:1->num. qcoefficient (&1) f (m one)))
                      (laurent_embed complex_ring
                        (\m:1->num. qcoefficient (&1) g (m one)))) =
                  ring_div (laurent_field complex_ring)
                   (laurent_embed complex_ring
                     (\m:1->num. qcoefficient (&1) (modular_slash (&w) gm f)
                      (m one)))
                   (laurent_embed complex_ring
                     (\m:1->num. qcoefficient (&1) (modular_slash (&w) gm g)
                      (m one)))) /\
     s = {x | ?k f g. modular_form k G f /\ modular_form k G g /\
                      ~(!n. qcoefficient (&1) g n = Cx(&0)) /\
                      x = ring_div (laurent_field complex_ring)
                           (laurent_embed complex_ring
                             (\m:1->num. qcoefficient (&1) f (m one)))
                           (laurent_embed complex_ring
                             (\m:1->num. qcoefficient (&1) g (m one)))}) /\
     (!w f g pf pg.
        modular_form w G f /\ modular_form w G g /\
        is_integral_qexp f pf /\ is_integral_qexp g pg /\
        ~(int_series_c rational_field pg =
          ring_0 (laurent_field rational_field))
        ==> ?y. y IN ring_carrier(qexp_function_field_c rational_field G) /\
                laurent_coeffmap (rational_field,complex_ring) Cx y =
                ring_div (laurent_field complex_ring)
                 (laurent_embed complex_ring
                   (\m:1->num. qcoefficient (&1) (modular_slash (&w) gm f)
                    (m one)))
                 (laurent_embed complex_ring
                   (\m:1->num. qcoefficient (&1) (modular_slash (&w) gm g)
                    (m one))))
     ==> ?sg. (!x. ~(x IN ring_carrier(qexp_function_field_c rational_field
         G)) ==> sg x = x) /\
              (!x. x IN ring_carrier(qexp_function_field_c rational_field G)
                   ==> sg x IN ring_carrier(qexp_function_field_c
                       rational_field G) /\
                       laurent_coeffmap (rational_field,complex_ring) Cx (sg
                           x) = p(laurent_coeffmap
                           (rational_field,complex_ring) Cx x)) /\
              ring_homomorphism(qexp_function_field_c rational_field G,
                                qexp_function_field_c rational_field G) sg`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th0 -> LABEL_TAC "psi"
    (MATCH_MP QEXP_FUNCTION_FIELD_C_SLASH_PULL_RATIONAL th0) THEN
    MP_TAC th0) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (fun th -> LABEL_TAC "H" th THEN
    MP_TAC(MATCH_MP FORM_RATIO_SLASH_PULL_HOM th) THEN
    MP_TAC(MATCH_MP FORM_RATIO_SLASH_PULL_NEG_INV th)) (LABEL_TAC "rat")) THEN
  DISCH_THEN(LABEL_TAC "ni") THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "mem")
    (CONJUNCTS_THEN2 (LABEL_TAC "am") (LABEL_TAC "cst"))) THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier(qexp_function_field_c rational_field G)
        ==> laurent_coeffmap (rational_field,complex_ring) Cx x IN s`
  (LABEL_TAC "c7") THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_COEFFMAP_CX_RATIO THEN
    EXISTS_TAC `G:mat2->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "H" (LABEL_TAC "pf" o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o
    CONJUNCT2) THEN
  REMOVE_THEN "H" (K ALL_TAC) THEN
  SUBGOAL_THEN `field(laurent_field rational_field)` ASSUME_TAC THENL
   [MESON_TAC[LAURENT_FIELD; FIELD_RATIONAL_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`rational_field`; `complex_ring`; `Cx`]
    RING_HOMOMORPHISM_LAURENT_COEFFMAP) THEN
  REWRITE_TAC[FIELD_RATIONAL_FIELD; FIELD_COMPLEX_RING; cxhom] THEN
  DISCH_TAC THEN
  MAP_EVERY (fun th -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP th))
   [RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1; RING_HOMOMORPHISM_NEG;
    RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_MUL] THEN
  MP_TAC(ISPECL [`laurent_field rational_field`; `laurent_field complex_ring`;
                 `laurent_coeffmap (rational_field,complex_ring) Cx`]
    FIELD_HOMOMORPHISM_INV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN `ring_carrier(qexp_function_field_c rational_field G)
                subfield_of laurent_field rational_field` ASSUME_TAC THENL
   [REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
    MATCH_MP_TAC SUBFIELD_SUBFIELD_GENERATED THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[subfield_of; subring_of;
    SUBSET]) THEN
  SUBGOAL_THEN
   `ring_0 (qexp_function_field_c rational_field G) =
      ring_0 (laurent_field rational_field) /\
    ring_1 (qexp_function_field_c rational_field G) =
      ring_1 (laurent_field rational_field) /\
    ring_neg (qexp_function_field_c rational_field G) =
      ring_neg (laurent_field rational_field) /\
    ring_add (qexp_function_field_c rational_field G) =
      ring_add (laurent_field rational_field) /\
    ring_mul (qexp_function_field_c rational_field G) =
      ring_mul (laurent_field rational_field)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[QEXP_FUNCTION_FIELD_C; SUBFIELD_GENERATED]; ALL_TAC] THEN
  MP_TAC(ISPECL [`rational_field`; `complex_ring`; `Cx`]
    LAURENT_COEFFMAP_INJECTIVE) THEN
  REWRITE_TAC[FIELD_RATIONAL_FIELD; FIELD_COMPLEX_RING; cxhom] THEN
  DISCH_THEN(LABEL_TAC "inj") THEN
  USE_THEN "psi" (MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  DISCH_THEN(X_CHOOSE_THEN `sg0:(((1->num)->real)#((1->num)->real)->bool)->
                       (((1->num)->real)#((1->num)->real)->bool)` (LABEL_TAC
                           "sgdef")) THEN
  EXISTS_TAC
   `\x. if x IN ring_carrier(qexp_function_field_c rational_field G)
        then (sg0:(((1->num)->real)#((1->num)->real)->bool)->
                  (((1->num)->real)#((1->num)->real)->bool)) x else x` THEN
  REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [SIMP_TAC[];
    ASM_SIMP_TAC[];
    ASM_REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    SUBGOAL_THEN `p(ring_0(laurent_field complex_ring)) =
                  ring_0(laurent_field complex_ring) /\
                  p(ring_1(laurent_field complex_ring)) =
                  ring_1(laurent_field complex_ring)` STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPEC `complex_ring` LAURENT_CONST) THEN
      REWRITE_TAC[FIELD_COMPLEX_RING] THEN
      DISCH_THEN(fun th -> MP_TAC(MATCH_MP RING_HOMOMORPHISM_0 (CONJUNCT1 th))
        THEN MP_TAC(MATCH_MP RING_HOMOMORPHISM_1 (CONJUNCT1 th))) THEN
      REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN
      REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
      USE_THEN "cst" (fun th -> REWRITE_TAC[th]);
      ALL_TAC]  THEN
    REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    USE_THEN "inj" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_0; RING_1; RING_NEG; RING_ADD; RING_MUL]]);;

(* Slash pulls by gm and its adjugate are mutually inverse.                   *)

(* The pulls by gm and by its adjugate are mutually inverse on the *)
(* ratio field of G. *)
let FORM_RATIO_SLASH_PULL_ADJ_INVERSE = prove
 (`!G gm p q s.
     ring_mat2 (&1) (&1) (&0) (&1) IN G /\ gm IN group_carrier modular_group /\
     (!k h. modular_form k G h ==> modular_form k G (modular_slash (&k) gm h))
         /\
     (!k h. modular_form k G h
            ==> modular_form k G (modular_slash (&k) (mat2_adj gm) h)) /\
     (!w f g. modular_form w G f /\ modular_form w G g /\
              ~(!n. qcoefficient (&1) g n = Cx(&0))
              ==> p (ring_div (laurent_field complex_ring)
                      (laurent_embed complex_ring
                        (\m:1->num. qcoefficient (&1) f (m one)))
                      (laurent_embed complex_ring
                        (\m:1->num. qcoefficient (&1) g (m one)))) =
                  ring_div (laurent_field complex_ring)
                   (laurent_embed complex_ring
                     (\m:1->num. qcoefficient (&1) (modular_slash (&w) gm f)
                      (m one)))
                   (laurent_embed complex_ring
                     (\m:1->num. qcoefficient (&1) (modular_slash (&w) gm g)
                      (m one)))) /\
     (!w f g. modular_form w G f /\ modular_form w G g /\
              ~(!n. qcoefficient (&1) g n = Cx(&0))
              ==> q (ring_div (laurent_field complex_ring)
                      (laurent_embed complex_ring
                        (\m:1->num. qcoefficient (&1) f (m one)))
                      (laurent_embed complex_ring
                        (\m:1->num. qcoefficient (&1) g (m one)))) =
                  ring_div (laurent_field complex_ring)
                   (laurent_embed complex_ring
                     (\m:1->num. qcoefficient (&1)
                      (modular_slash (&w) (mat2_adj gm) f) (m one)))
                   (laurent_embed complex_ring
                     (\m:1->num. qcoefficient (&1)
                      (modular_slash (&w) (mat2_adj gm) g) (m
                         one)))) /\
     s = {x | ?k f g. modular_form k G f /\ modular_form k G g /\
                      ~(!n. qcoefficient (&1) g n = Cx(&0)) /\
                      x = ring_div (laurent_field complex_ring)
                           (laurent_embed complex_ring
                             (\m:1->num. qcoefficient (&1) f (m one)))
                           (laurent_embed complex_ring
                             (\m:1->num. qcoefficient (&1) g (m one)))}
     ==> !z. z IN s ==> p(q z) = z /\ q(p z) = z`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "pf") (CONJUNCTS_THEN2 (LABEL_TAC "qf")
      SUBST1_TAC)))))) THEN
  SUBGOAL_THEN `mat2_adj gm IN group_carrier modular_group` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MAT2_ADJ_IN_SL2Z]; ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` (X_CHOOSE_THEN `f:complex->complex`
    (X_CHOOSE_THEN `g:complex->complex` STRIP_ASSUME_TAC))) THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
    try fst(dest_var(lhs(concl th))) = "z" with Failure _ -> false)) THEN
  SUBGOAL_THEN
   `!A B. A IN group_carrier modular_group /\
       B IN group_carrier modular_group /\
          (!k h. modular_form k G h
           ==> modular_form k G (modular_slash (&k) A h)) /\
          (!k h. modular_form k G h
           ==> modular_form k G (modular_slash (&k) B h)) /\
          (!k (h:complex->complex) z. z IN upper_halfplane
                 ==> modular_slash (&k) A (modular_slash (&k) B h) z = h z)
          ==> !k (h:complex->complex).
                modular_form k G h /\ ~(!n. qcoefficient (&1) h n = Cx(&0))
                ==> modular_form k G (modular_slash (&k) B h) /\
                    ~(!n. qcoefficient (&1) (modular_slash (&k) B h) n =
                      Cx(&0)) /\
                    qcoefficient (&1)
                        (modular_slash (&k) A (modular_slash (&k) B h))
                        = qcoefficient (&1) h`
  (LABEL_TAC "aux") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      MATCH_MP_TAC FORM_SLASH_QCOEFF_NONZERO THEN EXISTS_TAC `G:mat2->bool`
      THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  USE_THEN "aux" (MP_TAC o SPECL [`gm:mat2`; `mat2_adj gm`]) THEN
  USE_THEN "aux" (MP_TAC o SPECL [`mat2_adj gm`; `gm:mat2`]) THEN
  ASM_SIMP_TAC[SLASH_ADJ_SLASH; SLASH_SLASH_ADJ] THEN
  REPEAT DISCH_TAC THEN CONJ_TAC THENL
   [USE_THEN "qf" (MP_TAC o SPECL [`k:num`; `f:complex->complex`;
      `g:complex->complex`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "pf"
    (MP_TAC o SPECL [`k:num`; `modular_slash (&k) (mat2_adj gm) f`;
      `modular_slash (&k) (mat2_adj gm) (g:complex->complex)`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN
     `qcoefficient (&1)
         (modular_slash (&k) gm
          (modular_slash (&k) (mat2_adj gm) (f:complex->complex))) =
      qcoefficient (&1) f /\
      qcoefficient (&1)
          (modular_slash (&k) gm
           (modular_slash (&k) (mat2_adj gm) (g:complex->complex))) =
      qcoefficient (&1) g` (fun th -> REWRITE_TAC[th]) THEN
    CONJ_TAC THEN MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
    ASM_SIMP_TAC[SLASH_ADJ_SLASH];
    USE_THEN "pf" (MP_TAC o SPECL [`k:num`; `f:complex->complex`;
      `g:complex->complex`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "qf" (MP_TAC o SPECL [`k:num`; `modular_slash (&k) gm f`;
      `modular_slash (&k) gm (g:complex->complex)`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN
     `qcoefficient (&1)
         (modular_slash (&k) (mat2_adj gm)
          (modular_slash (&k) gm (f:complex->complex))) =
      qcoefficient (&1) f /\
      qcoefficient (&1)
          (modular_slash (&k) (mat2_adj gm)
           (modular_slash (&k) gm (g:complex->complex))) =
      qcoefficient (&1) g` (fun th -> REWRITE_TAC[th]) THEN
    CONJ_TAC THEN MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
    ASM_SIMP_TAC[SLASH_SLASH_ADJ]]);;

(* The slash automorphism of the rational q-expansion function field.         *)

(* A matrix of SL2(Z) normalizing the forms of G (with T in G) whose       *)
(* slash and its adjugate's keep the integral generators rational gives    *)
(* a Galois automorphism of the rational q-expansion field of G.           *)
let QEXP_FUNCTION_FIELD_C_SLASH_AUTOMORPHISM =
  (* local copy of RING_HOMOMORPHISM_RATIONAL_COMPLEX_CX, *)
  (* FLT/modcurve_unitseries.ml *)
  let cxhom = prove
   (`ring_homomorphism(rational_field,complex_ring) Cx`,
    REWRITE_TAC[ring_homomorphism; RATIONAL_FIELD_CLAUSES;
                COMPLEX_RING_CLAUSES; SUBSET; IN_UNIV;
                CX_NEG; CX_ADD; CX_MUL]) in
  prove
 (`!G gm.
     (ring_mat2 (&1) (&1) (&0) (&1):mat2) IN G /\
         gm IN group_carrier modular_group /\
     (!k h. modular_form k G h ==> modular_form k G (modular_slash (&k) gm h))
         /\
     (!k h. modular_form k G h
            ==> modular_form k G (modular_slash (&k) (mat2_adj gm) h)) /\
     (!w f g pf pg.
        modular_form w G f /\ modular_form w G g /\
        is_integral_qexp f pf /\ is_integral_qexp g pg /\
        ~(int_series_c rational_field pg =
          ring_0 (laurent_field rational_field))
        ==> ?y. y IN ring_carrier(qexp_function_field_c rational_field G) /\
                laurent_coeffmap (rational_field,complex_ring) Cx y =
                ring_div (laurent_field complex_ring)
                 (laurent_embed complex_ring
                   (\m:1->num. qcoefficient (&1) (modular_slash (&w) gm f)
                    (m one)))
                 (laurent_embed complex_ring
                   (\m:1->num. qcoefficient (&1) (modular_slash (&w) gm g)
                    (m one))))
                       /\
     (!w f g pf pg.
        modular_form w G f /\ modular_form w G g /\
        is_integral_qexp f pf /\ is_integral_qexp g pg /\
        ~(int_series_c rational_field pg =
          ring_0 (laurent_field rational_field))
        ==> ?y. y IN ring_carrier(qexp_function_field_c rational_field G) /\
                laurent_coeffmap (rational_field,complex_ring) Cx y =
                ring_div (laurent_field complex_ring)
                 (laurent_embed complex_ring
                   (\m:1->num. qcoefficient (&1)
                    (modular_slash (&w) (mat2_adj gm) f)
                    (m one)))
                 (laurent_embed complex_ring
                   (\m:1->num. qcoefficient (&1)
                    (modular_slash (&w) (mat2_adj gm) g)
                    (m one))))
     ==> ?sg. sg IN group_carrier
                 (galois_group(rational_field,
                               qexp_function_field_c rational_field G)
                              (laurent_const rational_field)) /\
              !w f g pf pg.
                modular_form w G f /\ modular_form w G g /\
                is_integral_qexp f pf /\ is_integral_qexp g pg /\
                ~(int_series_c rational_field pg =
                  ring_0 (laurent_field rational_field))
                ==> laurent_coeffmap (rational_field,complex_ring) Cx
                     (sg (ring_div (laurent_field rational_field)
                           (int_series_c rational_field pf)
                           (int_series_c rational_field pg))) =
                    ring_div (laurent_field complex_ring)
                     (laurent_embed complex_ring
                       (\m:1->num. qcoefficient (&1) (modular_slash (&w) gm f)
                        (m one)))
                     (laurent_embed complex_ring
                       (\m:1->num. qcoefficient (&1) (modular_slash (&w) gm g)
                        (m one)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "ratp") (LABEL_TAC "ratq")))))) THEN
  SUBGOAL_THEN `mat2_adj gm IN group_carrier modular_group` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MAT2_ADJ_IN_SL2Z]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:mat2->bool`; `gm:mat2`] FORM_RATIO_SLASH_PULL_EXISTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
      `p:(((1->num)->complex)#((1->num)->complex)->bool)->(((1->num)->
      complex)#((1->num)->complex)->bool)` (LABEL_TAC "pf")) THEN
  MP_TAC(ISPECL [`G:mat2->bool`; `mat2_adj gm`]
    FORM_RATIO_SLASH_PULL_EXISTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
      `q:(((1->num)->complex)#((1->num)->complex)->bool)->(((1->num)->
      complex)#((1->num)->complex)->bool)` (LABEL_TAC "qf")) THEN
  MP_TAC(ISPECL [`G:mat2->bool`; `gm:mat2`;
      `p:(((1->num)->complex)#((1->num)->complex)->bool)->(((1->num)->
      complex)#((1->num)->complex)->bool)`;
    `{x | ?k f g. modular_form k G f /\ modular_form k G g /\
                ~(!n. qcoefficient (&1) g n = Cx(&0)) /\
                x = ring_div (laurent_field complex_ring)
                     (laurent_embed complex_ring
                       (\m:1->num. qcoefficient (&1) f (m one)))
                     (laurent_embed complex_ring
                       (\m:1->num. qcoefficient (&1) g (m one)))}`]
                           QEXP_FUNCTION_FIELD_C_SLASH_PULL_HOM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
      `sg:(((1->num)->real)#((1->num)->real)->bool)->(((1->num)->real)#((1->
      num)->real)->bool)` (CONJUNCTS_THEN2 (LABEL_TAC "sg1")
    (CONJUNCTS_THEN2 (LABEL_TAC "sg2") (LABEL_TAC "sg3")))) THEN
  MP_TAC(ISPECL [`G:mat2->bool`; `mat2_adj gm`;
      `q:(((1->num)->complex)#((1->num)->complex)->bool)->(((1->num)->
      complex)#((1->num)->complex)->bool)`;
    `{x | ?k f g. modular_form k G f /\ modular_form k G g /\
                ~(!n. qcoefficient (&1) g n = Cx(&0)) /\
                x = ring_div (laurent_field complex_ring)
                     (laurent_embed complex_ring
                       (\m:1->num. qcoefficient (&1) f (m one)))
                     (laurent_embed complex_ring
                       (\m:1->num. qcoefficient (&1) g (m one)))}`]
                           QEXP_FUNCTION_FIELD_C_SLASH_PULL_HOM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
      `sq:(((1->num)->real)#((1->num)->real)->bool)->(((1->num)->real)#((1->
      num)->real)->bool)` (CONJUNCTS_THEN2 (LABEL_TAC "sq1")
    (CONJUNCTS_THEN2 (LABEL_TAC "sq2") (LABEL_TAC "sq3")))) THEN
  MP_TAC(ISPECL [`G:mat2->bool`; `gm:mat2`;
      `p:(((1->num)->complex)#((1->num)->complex)->bool)->(((1->num)->
      complex)#((1->num)->complex)->bool)`;
    `q:(((1->num)->complex)#((1->num)->complex)->bool)->(((1->num)->
        complex)#((1->num)->complex)->bool)`; `{x | ?k f g. modular_form k G f
        /\ modular_form k G g /\
                ~(!n. qcoefficient (&1) g n = Cx(&0)) /\
                x = ring_div (laurent_field complex_ring)
                     (laurent_embed complex_ring
                       (\m:1->num. qcoefficient (&1) f (m one)))
                     (laurent_embed complex_ring
                       (\m:1->num. qcoefficient (&1) g (m one)))}`]
                           FORM_RATIO_SLASH_PULL_ADJ_INVERSE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "pq")] THEN
  MP_TAC(ISPECL [`G:mat2->bool`; `gm:mat2`;
      `p:(((1->num)->complex)#((1->num)->complex)->bool)->(((1->num)->
      complex)#((1->num)->complex)->bool)`;
    `{x | ?k f g. modular_form k G f /\ modular_form k G g /\
                ~(!n. qcoefficient (&1) g n = Cx(&0)) /\
                x = ring_div (laurent_field complex_ring)
                     (laurent_embed complex_ring
                       (\m:1->num. qcoefficient (&1) f (m one)))
                     (laurent_embed complex_ring
                       (\m:1->num. qcoefficient (&1) g (m one)))}`]
                           FORM_RATIO_SLASH_PULL_HOM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "cst" o CONJUNCT2 o CONJUNCT2) THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier(qexp_function_field_c rational_field G) ==>
       laurent_coeffmap (rational_field,complex_ring) Cx x IN {x | ?k f g.
       modular_form k G f /\ modular_form k G g /\
                ~(!n. qcoefficient (&1) g n = Cx(&0)) /\
                x = ring_div (laurent_field complex_ring)
                     (laurent_embed complex_ring
                       (\m:1->num. qcoefficient (&1) f (m one)))
                     (laurent_embed complex_ring
                       (\m:1->num. qcoefficient (&1) g (m one)))}`
  (LABEL_TAC "c7") THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_COEFFMAP_CX_RATIO THEN
    EXISTS_TAC `G:mat2->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rational_field`; `complex_ring`; `Cx`]
    LAURENT_COEFFMAP_INJECTIVE) THEN
  REWRITE_TAC[FIELD_RATIONAL_FIELD; FIELD_COMPLEX_RING; cxhom] THEN
  DISCH_THEN(LABEL_TAC "inj") THEN
  SUBGOAL_THEN `ring_carrier(qexp_function_field_c rational_field G) SUBSET
      ring_carrier(laurent_field rational_field)`
  ASSUME_TAC THENL
   [REWRITE_TAC[QEXP_FUNCTION_FIELD_C; RING_CARRIER_SUBFIELD_GENERATED_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `(!x.
      sg((sq:(((1->num)->real)#((1->num)->real)->bool)->(((1->num)->
      real)#((1->num)->real)->bool)) x) = x) /\ (!x.
      sq((sg:(((1->num)->real)#((1->num)->real)->bool)->(((1->num)->
      real)#((1->num)->real)->bool)) x) = x)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN X_GEN_TAC `x:(((1->num)->real)#((1->num)->real)->bool)` THEN
    ASM_CASES_TAC `x IN ring_carrier(qexp_function_field_c rational_field G)`
        THEN ASM_SIMP_TAC[] THEN
    USE_THEN "inj" MATCH_MP_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SUBSET]) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
      `sg:(((1->num)->real)#((1->num)->real)->bool)->(((1->num)->real)#((1->
      num)->real)->bool)` THEN CONJ_TAC THENL
   [REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC PERMUTES_BIJECTIONS THEN EXISTS_TAC
         `sq:(((1->num)->real)#((1->num)->real)->bool)->(((1->num)->
         real)#((1->num)->real)->bool)` THEN
      ASM_SIMP_TAC[];
      REWRITE_TAC[ring_automorphism; ring_isomorphism; ring_isomorphisms] THEN
      EXISTS_TAC
          `sq:(((1->num)->real)#((1->num)->real)->bool)->(((1->num)->
          real)#((1->num)->real)->bool)` THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `c:real` THEN DISCH_TAC THEN
      MP_TAC(ISPEC `rational_field` LAURENT_CONST) THEN
      REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN STRIP_TAC THEN
      SUBGOAL_THEN `laurent_const rational_field c IN
          ring_carrier(qexp_function_field_c rational_field G)` ASSUME_TAC THENL
       [REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
        MATCH_MP_TAC(REWRITE_RULE[SUBSET] SUBFIELD_GENERATED_SUBSET_CARRIER)
            THEN
        REWRITE_TAC[IN_INTER; IN_UNION; IN_IMAGE] THEN ASM_SIMP_TAC[] THEN
        DISJ1_TAC THEN EXISTS_TAC `c:real` THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      USE_THEN "inj" MATCH_MP_TAC THEN
      RULE_ASSUM_TAC(REWRITE_RULE[SUBSET]) THEN ASM_SIMP_TAC[] THEN
      MP_TAC(ISPECL [`rational_field`; `complex_ring`; `Cx`; `c:real`]
        LAURENT_COEFFMAP_CONST) THEN
      REWRITE_TAC[FIELD_RATIONAL_FIELD; FIELD_COMPLEX_RING; cxhom;
                  ASSUME `c IN ring_carrier rational_field`] THEN
      DISCH_THEN SUBST1_TAC THEN USE_THEN "cst" (fun th -> REWRITE_TAC[th])];
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ring_div (laurent_field rational_field)
                   (int_series_c rational_field pf)
                   (int_series_c rational_field pg) IN
                       ring_carrier(qexp_function_field_c rational_field G)`
                       ASSUME_TAC THENL
     [MP_TAC(ISPECL [`rational_field`; `G:mat2->bool`]
        QEXP_FUNCTION_FIELD_C_INT_FORM_RATIOS) THEN
      REWRITE_TAC[FIELD_RATIONAL_FIELD; SUBSET; INT_FORM_RATIOS_C] THEN
      DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
      MAP_EVERY EXISTS_TAC [`w:num`; `f:complex->complex`;
        `g:complex->complex`; `pf:(1->num)->int`; `pg:(1->num)->int`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`f:complex->complex`; `g:complex->complex`;
                   `pf:(1->num)->int`; `pg:(1->num)->int`]
      LAURENT_COEFFMAP_CX_INTEGRAL_RATIO) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    USE_THEN "pf" (MP_TAC o SPECL [`w:num`; `f:complex->complex`;
      `g:complex->complex`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]]);;

(* Rational slash for Gamma1(M) by matrices of Gamma0(M).                     *)

(* For A in Gamma0(M) the slash by A of a ratio of integral q-expansions   *)
(* of forms for Gamma1(M) is again (the image under Cx of) an element of   *)
(* the rational q-expansion field.                                         *)
let GAMMA1_SLASH_GAMMA0_RATIO_RATIONAL =
  (* local copy of RING_HOMOMORPHISM_RATIONAL_COMPLEX_CX, *)
  (* FLT/modcurve_unitseries.ml *)
  let cxhom = prove
   (`ring_homomorphism(rational_field,complex_ring) Cx`,
    REWRITE_TAC[ring_homomorphism; RATIONAL_FIELD_CLAUSES;
                COMPLEX_RING_CLAUSES; SUBSET; IN_UNIV;
                CX_NEG; CX_ADD; CX_MUL]) in
  prove
 (`!M A w (f:complex->complex) (g:complex->complex) pf pg.
     ~(M = 0) /\ A IN congruence_subgroup_0 M /\
     modular_form w (congruence_subgroup_1 M) f /\
         modular_form w (congruence_subgroup_1 M) g /\
     is_integral_qexp f pf /\ is_integral_qexp g pg /\
     ~(int_series_c rational_field pg = ring_0 (laurent_field rational_field))
     ==> ?y. y IN
         ring_carrier(qexp_function_field_c rational_field
                      (congruence_subgroup_1
         M)) /\
             laurent_coeffmap (rational_field,complex_ring) Cx y =
             ring_div (laurent_field complex_ring)
              (laurent_embed complex_ring
                (\m:1->num. qcoefficient (&1) (modular_slash (&w) A f)
                 (m one)))
              (laurent_embed complex_ring
                (\m:1->num. qcoefficient (&1) (modular_slash (&w) A g)
                 (m one)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`M:num`; `w:num`; `f:complex->complex`; `pf:(1->num)->int`;
                 `A:mat2`] GAMMA0_SLASH_INTEGRAL_QEXP_CMUL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `D:int` (X_CHOOSE_THEN `f1:complex->complex`
    (X_CHOOSE_THEN `p1:(1->num)->int` STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`M:num`; `w:num`; `g:complex->complex`; `pg:(1->num)->int`;
                 `A:mat2`] GAMMA0_SLASH_INTEGRAL_QEXP_CMUL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `D':int` (X_CHOOSE_THEN `g1:complex->complex`
    (X_CHOOSE_THEN `q1:(1->num)->int` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `!k (h:complex->complex). modular_form k
      (congruence_subgroup_1 M) h
                ==> qexp1 h` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC QEXP1_MODULAR_FORM_TPOW THEN
    MAP_EVERY EXISTS_TAC [`k:num`; `congruence_subgroup_1 M`] THEN
    ASM_REWRITE_TAC[CONGRUENCE_SUBGROUP_1_TRANSLATION];
    ALL_TAC] THEN
  SUBGOAL_THEN `modular_form w (congruence_subgroup_1 M)
      (modular_slash (&w) A (f:complex->complex)) /\
                modular_form w (congruence_subgroup_1 M)
                    (modular_slash (&w) A (g:complex->complex))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC MODULAR_FORM_SLASH_GAMMA0 THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `qexp1 (f1:complex->complex) /\ qexp1 (g1:complex->complex) /\
                qexp1 (modular_slash (&w) A (f:complex->complex)) /\
                qexp1 (modular_slash (&w) A (g:complex->complex))`
                STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `w:num` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:complex->complex`; `g:complex->complex`;
                 `pf:(1->num)->int`; `pg:(1->num)->int`]
    LAURENT_COEFFMAP_CX_INTEGRAL_RATIO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
  `~(!n. qcoefficient (&1) (modular_slash (&w) A (g:complex->complex)) n =
     Cx(&0))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FORM_SLASH_QCOEFF_NONZERO THEN
    EXISTS_TAC `congruence_subgroup_1 M` THEN
    ASM_SIMP_TAC[CONGRUENCE_SUBGROUP_1_TRANSLATION] THEN
    ASM_MESON_TAC[GAMMA0_IN_SL2Z];
    ALL_TAC] THEN
  ABBREV_TAC `Fq = \z. Cx(real_of_int D') * (f1:complex->complex) z` THEN
  ABBREV_TAC `Gq = \z. Cx(real_of_int D) * (g1:complex->complex) z` THEN
  SUBGOAL_THEN
   `modular_form w (congruence_subgroup_1 M) Fq /\
       modular_form w (congruence_subgroup_1 M) Gq /\
    is_integral_qexp Fq (\m:1->num. (D':int) * (p1:(1->num)->int) m) /\
        is_integral_qexp Gq (\m:1->num. (D:int) * (q1:(1->num)->int) m) /\
    !z. z IN upper_halfplane
        ==> Fq z * modular_slash (&w) A (g:complex->complex) z =
            modular_slash (&w) A (f:complex->complex) z * Gq z`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["Fq"; "Gq"] THEN
    SIMP_TAC[MODULAR_FORM_CMUL;
      ASSUME `modular_form w (congruence_subgroup_1 M) (f1:complex->complex)`;
      ASSUME `modular_form w (congruence_subgroup_1 M) (g1:complex->complex)`]
      THEN
    REWRITE_TAC[IS_INTEGRAL_QEXP] THEN
    SIMP_TAC[QCOEFF_CMUL_QEXP1; ASSUME `qexp1 (f1:complex->complex)`;
             ASSUME `qexp1 (g1:complex->complex)`] THEN
    REWRITE_TAC[REWRITE_RULE[IS_INTEGRAL_QEXP]
                 (ASSUME `is_integral_qexp (f1:complex->complex) p1`);
                REWRITE_RULE[IS_INTEGRAL_QEXP]
                 (ASSUME `is_integral_qexp (g1:complex->complex) q1`);
                int_mul_th; CX_MUL] THEN
    SIMP_TAC[ASSUME `!z. z IN upper_halfplane ==> (f1:complex->complex) z =
                         Cx(real_of_int D) * modular_slash (&w) A f z`;
             ASSUME `!z. z IN upper_halfplane ==> (g1:complex->complex) z =
                         Cx(real_of_int D') * modular_slash (&w) A g z`] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(real_of_int D = &0) /\ ~(real_of_int D' = &0)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(!n. qcoefficient (&1) Gq n = Cx(&0))` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `qcoefficient (&1) Gq =
      \n. Cx(real_of_int D) *
          Cx(real_of_int D') *
              qcoefficient (&1) (modular_slash (&w) A (g:complex->complex)) n`
    SUBST1_TAC THENL
     [EXPAND_TAC "Gq" THEN ASM_SIMP_TAC[QCOEFF_CMUL_QEXP1] THEN
      SUBGOAL_THEN
       `qcoefficient (&1) (g1:complex->complex) =
        qcoefficient (&1)
            (\z. Cx(real_of_int D') *
             modular_slash (&w) A (g:complex->complex) z)`
      SUBST1_TAC THENL
       [MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
        ASM_SIMP_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL
             [`Cx(real_of_int D')`; `modular_slash (&w) A
              (g:complex->complex)`]
        QCOEFF_CMUL_QEXP1) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[FUN_EQ_THM] THEN BETA_TAC THEN REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[COMPLEX_ENTIRE; CX_INJ];
    ALL_TAC] THEN
  EXISTS_TAC `ring_div (laurent_field rational_field)
               (int_series_c rational_field (\m:1->num. (D':int) *
                   (p1:(1->num)->int) m))
               (int_series_c rational_field (\m:1->num. (D:int) *
                   (q1:(1->num)->int) m))` THEN
  SUBGOAL_THEN `~(int_series_c rational_field (\m:1->num. (D:int) *
      (q1:(1->num)->int) m) =
                  ring_0 (laurent_field rational_field))` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(!n. qcoefficient (&1) Gq n = Cx(&0))` THEN
    REWRITE_TAC[GSYM LAURENT_EMBED_QCOEFF_EQ_0] THEN
    MP_TAC(ISPECL [`Gq:complex->complex`; `\m:1->num. (D:int) *
        (q1:(1->num)->int) m`]
      INT_SERIES_C_COMPLEX_OF_INTEGRAL_QEXP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`rational_field`; `complex_ring`; `Cx`;
                   `\m:1->num. (D:int) * (q1:(1->num)->int) m`]
                       LAURENT_COEFFMAP_INT_SERIES_C) THEN
    REWRITE_TAC[FIELD_RATIONAL_FIELD; FIELD_COMPLEX_RING; cxhom] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_LAURENT_COEFFMAP THEN
    REWRITE_TAC[FIELD_RATIONAL_FIELD; FIELD_COMPLEX_RING; cxhom];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `congruence_subgroup_1 M`]
      QEXP_FUNCTION_FIELD_C_INT_FORM_RATIOS) THEN
    REWRITE_TAC[FIELD_RATIONAL_FIELD; SUBSET; INT_FORM_RATIOS_C] THEN
    DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC [`w:num`; `Fq:complex->complex`;
      `Gq:complex->complex`; `\m:1->num. (D':int) * (p1:(1->num)->int) m`;
      `\m:1->num. (D:int) * (q1:(1->num)->int) m`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Fq:complex->complex`; `Gq:complex->complex`;
                 `\m:1->num. (D':int) * (p1:(1->num)->int) m`; `\m:1->num.
                     (D:int) * (q1:(1->num)->int) m`]
    LAURENT_COEFFMAP_CX_INTEGRAL_RATIO) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN `field(laurent_field complex_ring)` ASSUME_TAC THENL
   [MESON_TAC[LAURENT_FIELD; FIELD_COMPLEX_RING]; ALL_TAC] THEN
  SUBGOAL_THEN `qexp1 Fq /\ qexp1 Gq` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `w:num` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[FIELD_DIV_EQ_CROSS; LAURENT_EMBED_QCOEFF_IN;
               LAURENT_EMBED_QCOEFF_EQ_0] THEN
  W(fun (_,w) -> MP_TAC(ISPECL [`Fq:complex->complex`;
      `modular_slash (&w) A (g:complex->complex)`] QEXP1_LAURENT_SERIES_MUL)
      THEN
    MP_TAC(ISPECL
           [`modular_slash (&w) A (f:complex->complex)`; `Gq:complex->complex`]
      QEXP1_LAURENT_SERIES_MUL)) THEN
  ASM_SIMP_TAC[] THEN
  REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `m:1->num` THEN
  AP_THM_TAC THEN MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
  ASM_SIMP_TAC[]);;

(* Matrices of Gamma0(M) with congruent upper-left entries give equal slashed *)
(* q-coefficients on Gamma1(M).                                               *)

(* Slashes of a form for Gamma1(M) by two matrices of Gamma0(M) with       *)
(* congruent upper-left entries have the same q-expansion.                 *)
let GAMMA1_FORM_SLASH_GAMMA0_A_CONG = prove
 (`!M k (f:complex->complex) A B.
     modular_form k (congruence_subgroup_1 M) f /\
         A IN congruence_subgroup_0 M /\ B IN congruence_subgroup_0 M /\
     (A$1$1 == B$1$1) (mod &M)
     ==> qcoefficient (&1) (modular_slash (&k) A f) =
         qcoefficient (&1) (modular_slash (&k) B f)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  MATCH_MP_TAC SLASH_GAMMA0_CONG THEN EXISTS_TAC `M:num` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [UNDISCH_TAC `modular_form k (congruence_subgroup_1 M) (f:complex->complex)`
    THEN
    REWRITE_TAC[MODULAR_FORM] THEN MESON_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `((A:mat2)$1$1 == (B:mat2)$1$1) (mod &M)` THEN
  UNDISCH_TAC `(A:mat2) IN congruence_subgroup_0 M` THEN
  UNDISCH_TAC `(B:mat2) IN congruence_subgroup_0 M`
      THEN
  SPEC_TAC(`A:mat2`,`A:mat2`) THEN SPEC_TAC(`B:mat2`,`B:mat2`) THEN
  REWRITE_TAC[FORALL_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2; RING_MAT2_COMPONENT]
  THEN
  CONV_TAC INTEGER_RULE);;

(* The diamond automorphism exists for d coprime to M.                       *)

(* ------------------------------------------------------------------------- *)
(* EXISTS_IS_DIAMOND_AUT: for d coprime to M there is a Galois automorphism *)
(* of x1_function_field M over the rationals acting as the diamond operator *)
(* <d>.                                                                     *)
(* ------------------------------------------------------------------------- *)
let EXISTS_IS_DIAMOND_AUT = prove
 (`!M d. ~(M = 0) /\ coprime(d,M)
         ==> ?s. s IN group_carrier
                   (galois_group (rational_field,x1_function_field M)
                     (laurent_const rational_field)) /\
                 is_diamond_aut M d s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`M:num`; `d:num`] GAMMA0_EXISTS_MAT2_A_CONG) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `gm:mat2` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`congruence_subgroup_1 M`; `gm:mat2`]
    QEXP_FUNCTION_FIELD_C_SLASH_AUTOMORPHISM) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[CONGRUENCE_SUBGROUP_1_TRANSLATION];
      ASM_MESON_TAC[GAMMA0_IN_SL2Z];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULAR_FORM_SLASH_GAMMA0 THEN
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULAR_FORM_SLASH_GAMMA0 THEN
      ASM_SIMP_TAC[GAMMA0_ADJ];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC GAMMA1_SLASH_GAMMA0_RATIO_RATIONAL THEN
      MAP_EVERY EXISTS_TAC [`pf:(1->num)->int`; `pg:(1->num)->int`] THEN
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC GAMMA1_SLASH_GAMMA0_RATIO_RATIONAL THEN
      MAP_EVERY EXISTS_TAC [`pf:(1->num)->int`; `pg:(1->num)->int`] THEN
      ASM_SIMP_TAC[GAMMA0_ADJ]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `sg:(((1->num)->real)#((1->num)->real)->bool)->
        (((1->num)->real)#((1->num)->real)->bool)`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sgf"))) THEN
  EXISTS_TAC
    `sg:(((1->num)->real)#((1->num)->real)->bool)->
        (((1->num)->real)#((1->num)->real)->bool)` THEN
  ASM_REWRITE_TAC[x1_function_field; x1_function_field_c; is_diamond_aut] THEN
  MAP_EVERY X_GEN_TAC [`k:num`; `f:complex->complex`; `g:complex->complex`;
    `pf:(1->num)->int`; `pg:(1->num)->int`; `gm':mat2`] THEN
  STRIP_TAC THEN
  USE_THEN "sgf" (MP_TAC o SPECL [`k:num`; `f:complex->complex`;
    `g:complex->complex`; `pf:(1->num)->int`; `pg:(1->num)->int`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[slash_qexp_c] THEN
  SUBGOAL_THEN
   `qcoefficient (&1) (modular_slash (&k) gm' (f:complex->complex)) =
    qcoefficient (&1) (modular_slash (&k) gm f) /\
    qcoefficient (&1) (modular_slash (&k) gm' (g:complex->complex)) =
    qcoefficient (&1) (modular_slash (&k) gm g)` (fun th -> REWRITE_TAC[th])
    THENL
   [CONJ_TAC THEN MATCH_MP_TAC GAMMA1_FORM_SLASH_GAMMA0_A_CONG THEN
    EXISTS_TAC `M:num` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `((gm':mat2)$1$1 == &d) (mod &M)` THEN
    UNDISCH_TAC `((gm:mat2)$1$1 == &d) (mod &M)` THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:num`; `M:num`; `g:complex->complex`; `pg:(1->num)->int`;
                 `gm:mat2`] SLASH_QEXP_C_NZ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[slash_qexp_c] THEN DISCH_TAC]
  THEN
  SUBGOAL_THEN `field(laurent_field complex_ring)` ASSUME_TAC THENL
   [MESON_TAC[LAURENT_FIELD; FIELD_COMPLEX_RING]; ALL_TAC] THEN
  ASM_SIMP_TAC[ring_div; GSYM RING_MUL_ASSOC; RING_INV; FIELD_MUL_LINV;
               RING_MUL_RID; LAURENT_EMBED_QCOEFF_IN]);;

(* Gamma0(M) normalizes Gamma1(M) (promoted copy of a local lemma of          *)
(* FLT/jonediamondcomm.ml).                                                   *)

let GAMMA1_CONJ_GAMMA0 = prove
 (`!M gm A. gm IN congruence_subgroup_0 M /\ A IN congruence_subgroup_1 M
            ==> ring_matrix_mul integer_ring
                (ring_matrix_mul integer_ring gm A) (mat2_adj gm) IN
                    congruence_subgroup_1 M /\
                ring_matrix_mul integer_ring gm A =
                ring_matrix_mul integer_ring
                    (ring_matrix_mul integer_ring
                     (ring_matrix_mul integer_ring gm A) (mat2_adj gm)) gm`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(A:mat2) IN congruence_subgroup_0 M /\
      (A$2$2 == &1) (mod &M) /\
                  ring_matrix_det integer_ring (gm:mat2) =
                      &1` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(A:mat2) IN congruence_subgroup_1 M` THEN
    UNDISCH_TAC `(gm:mat2) IN congruence_subgroup_0
       M` THEN
    STRUCT_CASES_TAC(ISPEC `gm:mat2` (cases "mat2")) THEN
    STRUCT_CASES_TAC(ISPEC `A:mat2` (cases "mat2")) THEN
    REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2; IN_GAMMA1; RING_MAT2_COMPONENT;
                INTEGER_MATRIX_DET_MAT2] THEN SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GAMMA0_MUL_ADJ_GAMMA1 THEN ASM_SIMP_TAC[GAMMA0_MUL] THEN
    MATCH_MP_TAC INT_CONG_TRANS THEN
    EXISTS_TAC `(gm:mat2)$2$2 * (A:mat2)$2$2` THEN
    ASM_SIMP_TAC[MAT2_D_MUL_GAMMA0] THEN
    UNDISCH_TAC `((A:mat2)$2$2 == &1) (mod &M)` THEN CONV_TAC INTEGER_RULE;
    REWRITE_TAC[GSYM INTEGER_MATRIX_MUL_ASSOC] THEN
    ASM_SIMP_TAC[MAT2_MUL_ADJ_LEFT; INTEGER_MATRIX_MUL_RID]]);;

(* Forms of Gamma1(M) INTER Gamma0(t) are closed under slashing by Gamma0(t). *)

let GAMMA1_INTER_GAMMA0_SLASH_GAMMA0 = prove
 (`!w M t (g:complex->complex) gm.
     M divides t /\
         modular_form w (congruence_subgroup_1 M INTER congruence_subgroup_0 t)
             g /\
     gm IN congruence_subgroup_0 t
     ==> modular_form w (congruence_subgroup_1 M INTER congruence_subgroup_0 t)
         (modular_slash (&w) gm g)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
         [`w:num`; `congruence_subgroup_1 M INTER congruence_subgroup_0 t`;
                 `congruence_subgroup_1 M INTER
                     congruence_subgroup_0 t`; `gm:mat2`;
                 `g:complex->complex`] MODULAR_FORM_SLASH_CONJ) THEN
  ANTS_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
  SUBGOAL_THEN `(gm:mat2) IN congruence_subgroup_0 M` ASSUME_TAC THENL
   [ASM_MESON_TAC[GAMMA0_MONO; SUBSET]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[GAMMA0_DET_POS];
    MESON_TAC[INTER_SUBSET; GAMMA0_SUBSET_SL2Z; SUBSET_TRANS];
    MESON_TAC[INTER_SUBSET; GAMMA0_SUBSET_SL2Z; SUBSET_TRANS];
    X_GEN_TAC `A:mat2` THEN REWRITE_TAC[IN_INTER] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`M:num`; `gm:mat2`; `A:mat2`] GAMMA1_CONJ_GAMMA0) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    EXISTS_TAC `ring_matrix_mul integer_ring
        (ring_matrix_mul integer_ring gm A) (mat2_adj gm)` THEN
    REWRITE_TAC[IN_INTER] THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC GAMMA0_MUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC GAMMA0_MUL THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC GAMMA0_ADJ THEN FIRST_ASSUM ACCEPT_TAC];
      FIRST_ASSUM ACCEPT_TAC]]);;

(* Rational slash on form ratios from integral slashed q-expansions, for any  *)
(* group.                                                                     *)

let FORM_RATIO_SLASH_RATIONAL_OF_CMUL =
  (* local copy of RING_HOMOMORPHISM_RATIONAL_COMPLEX_CX, *)
  (* FLT/modcurve_unitseries.ml *)
  let cxhom = prove
   (`ring_homomorphism(rational_field,complex_ring) Cx`,
    REWRITE_TAC[ring_homomorphism; RATIONAL_FIELD_CLAUSES;
                COMPLEX_RING_CLAUSES; SUBSET; IN_UNIV;
                CX_NEG; CX_ADD; CX_MUL]) in
  prove
 (`!G A w (f:complex->complex) (g:complex->complex) pf pg.
     (ring_mat2 (&1) (&1) (&0) (&1):mat2) IN G /\
         A IN group_carrier modular_group /\
     (!h. modular_form w G h ==> modular_form w G (modular_slash (&w) A h)) /\
     (!h p. modular_form w G h /\ is_integral_qexp h p
            ==> ?D p1. ~(D = &0) /\
                       is_integral_qexp
                           (\z. Cx(real_of_int D) * modular_slash (&w) A h z)
                                        p1) /\
     modular_form w G f /\ modular_form w G g /\
     is_integral_qexp f pf /\ is_integral_qexp g pg /\
     ~(int_series_c rational_field pg = ring_0 (laurent_field rational_field))
     ==> ?y. y IN ring_carrier(qexp_function_field_c rational_field G) /\
             laurent_coeffmap (rational_field,complex_ring) Cx y =
             ring_div (laurent_field complex_ring)
              (laurent_embed complex_ring
                (\m:1->num. qcoefficient (&1) (modular_slash (&w) A f)
                 (m one)))
              (laurent_embed complex_ring
                (\m:1->num. qcoefficient (&1) (modular_slash (&w) A g)
                 (m one)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!h p. modular_form w G h /\ is_integral_qexp h p
          ==> ?D h1 p1. ~(D = &0) /\ modular_form w G h1 /\
                        is_integral_qexp h1 p1 /\
                        (!z. z IN upper_halfplane
                             ==> h1 z =
                                 Cx(real_of_int D) * modular_slash (&w) A h z)`
  (LABEL_TAC "cm") THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`h:complex->complex`; `p:(1->num)->int`]) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`D:int`; `\z. Cx(real_of_int D) *
      modular_slash (&w) A (h:complex->complex) z`;
      `p1:(1->num)->int`] THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      MATCH_MP_TAC MODULAR_FORM_CMUL THEN REWRITE_TAC[ETA_AX] THEN
      ASM_SIMP_TAC[];
      ASM_REWRITE_TAC[];
      SIMP_TAC[]];
    ALL_TAC] THEN
  REMOVE_THEN "cm" (fun th ->
    MP_TAC(SPECL [`f:complex->complex`; `pf:(1->num)->int`] th) THEN
    MP_TAC(SPECL [`g:complex->complex`; `pg:(1->num)->int`] th)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `D':int` (X_CHOOSE_THEN `g1:complex->complex`
    (X_CHOOSE_THEN `q1:(1->num)->int` STRIP_ASSUME_TAC))) THEN
  DISCH_THEN(X_CHOOSE_THEN `D:int` (X_CHOOSE_THEN `f1:complex->complex`
    (X_CHOOSE_THEN `p1:(1->num)->int` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `!k (h:complex->complex). modular_form k G h
                ==> qexp1 h` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC QEXP1_MODULAR_FORM_TPOW THEN
    MAP_EVERY EXISTS_TAC [`k:num`; `G:mat2->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `modular_form w G (modular_slash (&w) A (f:complex->complex)) /\
                modular_form w G (modular_slash (&w) A (g:complex->complex))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `qexp1 (f1:complex->complex) /\ qexp1 (g1:complex->complex) /\
                qexp1 (modular_slash (&w) A (f:complex->complex)) /\
                qexp1 (modular_slash (&w) A (g:complex->complex))`
                STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `w:num` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:complex->complex`; `g:complex->complex`;
                 `pf:(1->num)->int`; `pg:(1->num)->int`]
    LAURENT_COEFFMAP_CX_INTEGRAL_RATIO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
  `~(!n. qcoefficient (&1) (modular_slash (&w) A (g:complex->complex)) n =
     Cx(&0))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FORM_SLASH_QCOEFF_NONZERO THEN EXISTS_TAC `G:mat2->bool` THEN
    ASM_SIMP_TAC[] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `Fq = \z. Cx(real_of_int D') * (f1:complex->complex) z` THEN
  ABBREV_TAC `Gq = \z. Cx(real_of_int D) * (g1:complex->complex) z` THEN
  SUBGOAL_THEN
   `modular_form w G Fq /\ modular_form w G Gq /\
    is_integral_qexp Fq (\m:1->num. (D':int) * (p1:(1->num)->int) m) /\
        is_integral_qexp Gq (\m:1->num. (D:int) * (q1:(1->num)->int) m) /\
    !z. z IN upper_halfplane
        ==> Fq z * modular_slash (&w) A (g:complex->complex) z =
            modular_slash (&w) A (f:complex->complex) z * Gq z`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["Fq"; "Gq"] THEN
    SIMP_TAC[MODULAR_FORM_CMUL;
      ASSUME `modular_form w G (f1:complex->complex)`;
      ASSUME `modular_form w G (g1:complex->complex)`] THEN
    REWRITE_TAC[IS_INTEGRAL_QEXP] THEN
    SIMP_TAC[QCOEFF_CMUL_QEXP1; ASSUME `qexp1 (f1:complex->complex)`;
             ASSUME `qexp1 (g1:complex->complex)`] THEN
    REWRITE_TAC[REWRITE_RULE[IS_INTEGRAL_QEXP]
                 (ASSUME `is_integral_qexp (f1:complex->complex) p1`);
                REWRITE_RULE[IS_INTEGRAL_QEXP]
                 (ASSUME `is_integral_qexp (g1:complex->complex) q1`);
                int_mul_th; CX_MUL] THEN
    SIMP_TAC[ASSUME `!z. z IN upper_halfplane ==> (f1:complex->complex) z =
                         Cx(real_of_int D) * modular_slash (&w) A f z`;
             ASSUME `!z. z IN upper_halfplane ==> (g1:complex->complex) z =
                         Cx(real_of_int D') * modular_slash (&w) A g z`] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(real_of_int D = &0) /\ ~(real_of_int D' = &0)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(!n. qcoefficient (&1) Gq n = Cx(&0))` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `qcoefficient (&1) Gq =
      \n. Cx(real_of_int D) *
          Cx(real_of_int D') *
              qcoefficient (&1) (modular_slash (&w) A (g:complex->complex)) n`
    SUBST1_TAC THENL
     [EXPAND_TAC "Gq" THEN ASM_SIMP_TAC[QCOEFF_CMUL_QEXP1] THEN
      SUBGOAL_THEN
       `qcoefficient (&1) (g1:complex->complex) =
        qcoefficient (&1)
            (\z. Cx(real_of_int D') *
             modular_slash (&w) A (g:complex->complex) z)`
      SUBST1_TAC THENL
       [MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
        ASM_SIMP_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL
             [`Cx(real_of_int D')`; `modular_slash (&w) A
              (g:complex->complex)`]
        QCOEFF_CMUL_QEXP1) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[FUN_EQ_THM] THEN BETA_TAC THEN REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[COMPLEX_ENTIRE; CX_INJ];
    ALL_TAC] THEN
  EXISTS_TAC `ring_div (laurent_field rational_field)
               (int_series_c rational_field (\m:1->num. (D':int) *
                   (p1:(1->num)->int) m))
               (int_series_c rational_field (\m:1->num. (D:int) *
                   (q1:(1->num)->int) m))` THEN
  SUBGOAL_THEN `~(int_series_c rational_field (\m:1->num. (D:int) *
      (q1:(1->num)->int) m) =
                  ring_0 (laurent_field rational_field))` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(!n. qcoefficient (&1) Gq n = Cx(&0))` THEN
    REWRITE_TAC[GSYM LAURENT_EMBED_QCOEFF_EQ_0] THEN
    MP_TAC(ISPECL [`Gq:complex->complex`; `\m:1->num. (D:int) *
        (q1:(1->num)->int) m`]
      INT_SERIES_C_COMPLEX_OF_INTEGRAL_QEXP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`rational_field`; `complex_ring`; `Cx`;
                   `\m:1->num. (D:int) * (q1:(1->num)->int) m`]
                       LAURENT_COEFFMAP_INT_SERIES_C) THEN
    REWRITE_TAC[FIELD_RATIONAL_FIELD; FIELD_COMPLEX_RING; cxhom] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_LAURENT_COEFFMAP THEN
    REWRITE_TAC[FIELD_RATIONAL_FIELD; FIELD_COMPLEX_RING; cxhom];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `G:mat2->bool`]
      QEXP_FUNCTION_FIELD_C_INT_FORM_RATIOS) THEN
    REWRITE_TAC[FIELD_RATIONAL_FIELD; SUBSET; INT_FORM_RATIOS_C] THEN
    DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC [`w:num`; `Fq:complex->complex`;
      `Gq:complex->complex`; `\m:1->num. (D':int) * (p1:(1->num)->int) m`;
      `\m:1->num. (D:int) * (q1:(1->num)->int) m`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Fq:complex->complex`; `Gq:complex->complex`;
                 `\m:1->num. (D':int) * (p1:(1->num)->int) m`; `\m:1->num.
                     (D:int) * (q1:(1->num)->int) m`]
    LAURENT_COEFFMAP_CX_INTEGRAL_RATIO) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN `field(laurent_field complex_ring)` ASSUME_TAC THENL
   [MESON_TAC[LAURENT_FIELD; FIELD_COMPLEX_RING]; ALL_TAC] THEN
  SUBGOAL_THEN `qexp1 Fq /\ qexp1 Gq` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `w:num` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[FIELD_DIV_EQ_CROSS; LAURENT_EMBED_QCOEFF_IN;
               LAURENT_EMBED_QCOEFF_EQ_0] THEN
  W(fun (_,w) -> MP_TAC(ISPECL [`Fq:complex->complex`;
      `modular_slash (&w) A (g:complex->complex)`] QEXP1_LAURENT_SERIES_MUL)
      THEN
    MP_TAC(ISPECL
           [`modular_slash (&w) A (f:complex->complex)`; `Gq:complex->complex`]
      QEXP1_LAURENT_SERIES_MUL)) THEN
  ASM_SIMP_TAC[] THEN
  REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `m:1->num` THEN
  AP_THM_TAC THEN MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
  ASM_SIMP_TAC[]);;

(* Gamma1(t) lies in Gamma1(M) INTER Gamma0(t) for M dividing t.              *)

let GAMMA1_SUBSET_GAMMA1_INTER_GAMMA0 = prove
 (`!M t. M divides t
  ==> congruence_subgroup_1 t SUBSET
      congruence_subgroup_1 M INTER congruence_subgroup_0 t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[num_divides] THEN DISCH_TAC THEN
  REWRITE_TAC[SUBSET; IN_INTER] THEN X_GEN_TAC `A:mat2` THEN
  STRUCT_CASES_TAC(ISPEC `A:mat2` (cases "mat2")) THEN
  REWRITE_TAC[IN_GAMMA1; IN_CONGRUENCE_SUBGROUP_0_MAT2] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN CONV_TAC INTEGER_RULE);;

(* Rational slash for Gamma1(M) INTER Gamma0(t) by matrices of Gamma0(t).     *)

let GAMMA1_INTER_GAMMA0_SLASH_RATIO_RATIONAL = prove
 (`!M t A w (f:complex->complex) (g:complex->complex) pf pg.
     ~(t = 0) /\ M divides t /\ A IN congruence_subgroup_0 t /\
     modular_form w (congruence_subgroup_1 M INTER congruence_subgroup_0 t) f
         /\
     modular_form w (congruence_subgroup_1 M INTER congruence_subgroup_0 t) g
         /\
     is_integral_qexp f pf /\ is_integral_qexp g pg /\
     ~(int_series_c rational_field pg = ring_0 (laurent_field rational_field))
     ==> ?y. y IN ring_carrier(qexp_function_field_c rational_field
                                (congruence_subgroup_1 M INTER
                                 congruence_subgroup_0 t)) /\
             laurent_coeffmap (rational_field,complex_ring) Cx y =
             ring_div (laurent_field complex_ring)
              (laurent_embed complex_ring
                (\m:1->num. qcoefficient (&1) (modular_slash (&w) A f)
                 (m one)))
              (laurent_embed complex_ring
                (\m:1->num. qcoefficient (&1) (modular_slash (&w) A g)
                 (m one)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FORM_RATIO_SLASH_RATIONAL_OF_CMUL THEN
  MAP_EVERY EXISTS_TAC [`pf:(1->num)->int`; `pg:(1->num)->int`] THEN
  ASM_REWRITE_TAC[IN_INTER; CONGRUENCE_SUBGROUP_1_TRANSLATION;
                  CONGRUENCE_SUBGROUP_0_TRANSLATION] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[GAMMA0_IN_SL2Z];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC GAMMA1_INTER_GAMMA0_SLASH_GAMMA0 THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`h:complex->complex`; `p:(1->num)->int`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`t:num`; `w:num`; `h:complex->complex`;
                   `p:(1->num)->int`; `A:mat2`]
      GAMMA0_SLASH_INTEGRAL_QEXP_CMUL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `modular_form w
          (congruence_subgroup_1 M INTER congruence_subgroup_0 t) h` THEN
      REWRITE_TAC[MODULAR_FORM_ALT] THEN DISCH_TAC THEN
      MATCH_MP_TAC MODULAR_FORM_MULT_SUBSET THEN
      EXISTS_TAC `congruence_subgroup_1 M INTER congruence_subgroup_0 t` THEN
      ASM_SIMP_TAC[GAMMA1_SUBSET_GAMMA1_INTER_GAMMA0];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `D:int` (X_CHOOSE_THEN `h1:complex->complex`
      (X_CHOOSE_THEN `p1:(1->num)->int` STRIP_ASSUME_TAC))) THEN
    MAP_EVERY EXISTS_TAC [`D:int`; `p1:(1->num)->int`] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `is_integral_qexp (h1:complex->complex) p1` THEN
    REWRITE_TAC[IS_INTEGRAL_QEXP] THEN
    SUBGOAL_THEN
     `qcoefficient (&1) (h1:complex->complex) =
      qcoefficient (&1) (\z. Cx(real_of_int D) * modular_slash (&w) A h z)`
     (fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN ASM_SIMP_TAC[]]);;

(* A matrix of Gamma0(Mm) with upper-left entry congruent to d mod M.         *)

let GAMMA0_MUL_EXISTS_MAT2_A_CONG = prove
 (`!M m d. ~(M = 0) /\ ~(m = 0) /\ coprime(d,M)
           ==> ?gm. gm IN congruence_subgroup_0 (M * m) /\
               (gm$1$1 == &d) (mod &M)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`M * m:num`; `M:num`; `d:num`] CHARACTER_LIFT_COPRIME) THEN
  ASM_REWRITE_TAC[MULT_EQ_0] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`M * m:num`; `b:num`] GAMMA0_EXISTS_MAT2_A_CONG) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `gm:mat2` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `gm:mat2` THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(b:num == d) (mod M)` THEN
  UNDISCH_TAC `((gm:mat2)$1$1 == &b) (mod &(M * m))` THEN
  REWRITE_TAC[num_congruent; GSYM INT_OF_NUM_MUL] THEN
  CONV_TAC INTEGER_RULE);;

(* Restriction of an endomorphism of a generated subfield.                    *)

let RING_HOMOMORPHISM_SUBFIELD_GENERATED_RESTRICT = prove
 (`!(r:A ring) s t (f:A->A).
     ring_homomorphism(subfield_generated r t,subfield_generated r t) f /\
     ring_carrier(subfield_generated r s) SUBSET
     ring_carrier(subfield_generated r t)
     ==> ring_homomorphism(subfield_generated r s,r) f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(subfield_generated r t,r) (f:A->A)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `ring_carrier(subfield_generated r (t:A->bool))`]
      RING_HOMOMORPHISM_INCLUSION) THEN
    REWRITE_TAC[SUBRING_GENERATED_BY_SUBFIELD_GENERATED] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`subfield_generated r (t:A->bool)`;
                   `subfield_generated r (t:A->bool)`; `r:A ring`;
                   `f:A->A`; `\x:A. x`] RING_HOMOMORPHISM_COMPOSE) THEN
    ASM_REWRITE_TAC[o_DEF; ETA_AX];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_carrier(subfield_generated r (s:A->bool))`;
                 `ring_carrier(subfield_generated r (t:A->bool))`]
    SUBRING_GENERATED_IDEMPOT_GEN) THEN
  REWRITE_TAC[SUBRING_GENERATED_BY_SUBFIELD_GENERATED] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBRING_GENERATED THEN
  ASM_REWRITE_TAC[]);;

(* Ring maps from a generated subfield agreeing on the generators agree.      *)

let RING_HOMOMORPHISMS_EQ_ON_SUBFIELD_GENERATED = prove
 (`!(r:A ring) s (l:B ring) f g.
     field r /\
     ring_homomorphism(subfield_generated r s,l) f /\
     ring_homomorphism(subfield_generated r s,l) g /\
     (!x. x IN s ==> f x = g x)
     ==> !x. x IN ring_carrier(subfield_generated r s) ==> f x = g x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A->B`; `g:A->B`; `subfield_generated r (s:A->bool)`;
                 `l:B ring`; `s:A->bool`]
    RING_HOMOMORPHISMS_EQ_FROM_SUBFIELD_GENERATED) THEN
  ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; SUBFIELD_GENERATED_IDEMPOT]);;

(* The slash automorphism agrees with the diamond automorphism on the         *)
(* function field of X_1(M).                                                  *)

let SLASH_AUT_EQ_DIAMOND_AUT_X1 =
  (* local copy of RING_HOMOMORPHISM_RATIONAL_COMPLEX_CX, *)
  (* FLT/modcurve_unitseries.ml *)
  let cxhom = prove
   (`ring_homomorphism(rational_field,complex_ring) Cx`,
    REWRITE_TAC[ring_homomorphism; RATIONAL_FIELD_CLAUSES;
                COMPLEX_RING_CLAUSES; SUBSET; IN_UNIV;
                CX_NEG; CX_ADD; CX_MUL]) in
  prove
 (`!M t d gm (sg:(((1->num)->real)#((1->num)->real)->bool)->
                 (((1->num)->real)#((1->num)->real)->bool)).
     ~(M = 0) /\ M divides t /\ coprime(d,M) /\
         gm IN congruence_subgroup_0 t /\
     (gm$1$1 == &d) (mod &M) /\
     sg IN group_carrier(galois_group(rational_field,
              qexp_function_field_c rational_field
                  (congruence_subgroup_1 M INTER congruence_subgroup_0 t))
              (laurent_const rational_field)) /\
     (!w f g pf pg.
        modular_form w (congruence_subgroup_1 M INTER congruence_subgroup_0 t)
            f /\
        modular_form w (congruence_subgroup_1 M INTER congruence_subgroup_0 t)
            g /\
        is_integral_qexp f pf /\ is_integral_qexp g pg /\
        ~(int_series_c rational_field pg =
          ring_0 (laurent_field rational_field))
        ==> laurent_coeffmap (rational_field,complex_ring) Cx
             (sg (ring_div (laurent_field rational_field)
                   (int_series_c rational_field pf)
                   (int_series_c rational_field pg))) =
            ring_div (laurent_field complex_ring)
             (laurent_embed complex_ring
               (\m:1->num. qcoefficient (&1) (modular_slash (&w) gm f)
                (m one)))
             (laurent_embed complex_ring
               (\m:1->num. qcoefficient (&1) (modular_slash (&w) gm g)
                (m one))))
     ==> !x. x IN ring_carrier(x1_function_field M)
             ==> sg x = diamond_aut M d x`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 6 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(LABEL_TAC "sgf") THEN
  MP_TAC(SPECL [`M:num`; `d:num`] EXISTS_IS_DIAMOND_AUT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `diamond_aut M d IN group_carrier(galois_group(rational_field,
       x1_function_field M) (laurent_const rational_field)) /\
    is_diamond_aut M d (diamond_aut M d)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[diamond_aut] THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(ACCEPT_TAC o SELECT_RULE);
    ALL_TAC] THEN
  SUBGOAL_THEN `(gm:mat2) IN congruence_subgroup_0 M` ASSUME_TAC THENL
   [ASM_SMT_TAC[GAMMA0_MONO; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `field(laurent_field complex_ring) /\
                field(laurent_field rational_field)` STRIP_ASSUME_TAC THENL
   [MESON_TAC[LAURENT_FIELD; FIELD_COMPLEX_RING; FIELD_RATIONAL_FIELD];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GALOIS_GROUP; IN_ELIM_THM; x1_function_field;
                              x1_function_field_c; ring_automorphism]) THEN
  REWRITE_TAC[x1_function_field; x1_function_field_c] THEN
  SUBGOAL_THEN
   `ring_homomorphism(qexp_function_field_c rational_field
                      (congruence_subgroup_1 M),
                      laurent_field rational_field) sg /\
    ring_homomorphism(qexp_function_field_c rational_field
                      (congruence_subgroup_1 M),
                      laurent_field rational_field) (diamond_aut M d)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN CONJ_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_SUBFIELD_GENERATED_RESTRICT THENL
     [EXISTS_TAC `IMAGE (laurent_const rational_field)
                    (ring_carrier rational_field) UNION
                  int_form_ratios_c rational_field
                      (congruence_subgroup_1 M INTER congruence_subgroup_0 t)`;
      EXISTS_TAC `IMAGE (laurent_const rational_field)
                    (ring_carrier rational_field) UNION
                  int_form_ratios_c rational_field (congruence_subgroup_1 M)`]
                  THEN
    REWRITE_TAC[GSYM QEXP_FUNCTION_FIELD_C; SUBSET_REFL] THEN
    ASM_SIMP_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM] THEN
    MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_MONO THEN SET_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
  MATCH_MP_TAC RING_HOMOMORPHISMS_EQ_ON_SUBFIELD_GENERATED THEN
  EXISTS_TAC `laurent_field rational_field` THEN
  REWRITE_TAC[ETA_AX] THEN ASM_REWRITE_TAC[GSYM QEXP_FUNCTION_FIELD_C] THEN
  REWRITE_TAC[IN_UNION; IN_IMAGE; INT_FORM_RATIOS_C; IN_ELIM_THM] THEN
  X_GEN_TAC `x:((1->num)->real)#((1->num)->real)->bool` THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_div (laurent_field rational_field) (int_series_c rational_field pf)
      (int_series_c rational_field pg) IN
    ring_carrier(qexp_function_field_c rational_field
                 (congruence_subgroup_1 M))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `congruence_subgroup_1 M`]
      QEXP_FUNCTION_FIELD_C_INT_FORM_RATIOS) THEN
    REWRITE_TAC[FIELD_RATIONAL_FIELD; SUBSET; INT_FORM_RATIOS_C;
                IN_ELIM_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`w:num`; `f:complex->complex`;
      `g:complex->complex`; `pf:(1->num)->int`; `pg:(1->num)->int`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `modular_form w
      (congruence_subgroup_1 M INTER congruence_subgroup_0 t) f /\
                modular_form w
                    (congruence_subgroup_1 M INTER congruence_subgroup_0 t) g`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REWRITE_TAC[MODULAR_FORM_ALT] THEN
    MATCH_MP_TAC MODULAR_FORM_MULT_SUBSET THEN
    EXISTS_TAC `congruence_subgroup_1 M` THEN
    REWRITE_TAC[INTER_SUBSET] THEN ASM_REWRITE_TAC[GSYM MODULAR_FORM_ALT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(laurent_field rational_field,laurent_field complex_ring)
      (laurent_coeffmap (rational_field,complex_ring) Cx)` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_LAURENT_COEFFMAP THEN
    REWRITE_TAC[FIELD_RATIONAL_FIELD; FIELD_COMPLEX_RING; cxhom];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rational_field`; `complex_ring`; `Cx`]
    LAURENT_COEFFMAP_INJECTIVE) THEN
  REWRITE_TAC[FIELD_RATIONAL_FIELD; FIELD_COMPLEX_RING; cxhom] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  USE_THEN "sgf" (MP_TAC o SPECL [`w:num`; `f:complex->complex`;
    `g:complex->complex`; `pf:(1->num)->int`; `pg:(1->num)->int`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  UNDISCH_TAC `is_diamond_aut M d (diamond_aut M d)` THEN
  REWRITE_TAC[is_diamond_aut] THEN
  DISCH_THEN(MP_TAC o SPECL [`w:num`; `f:complex->complex`;
    `g:complex->complex`; `pf:(1->num)->int`; `pg:(1->num)->int`;
    `gm:mat2`] o CONJUNCT2) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[slash_qexp_c] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`w:num`; `M:num`; `g:complex->complex`; `pg:(1->num)->int`;
                 `gm:mat2`] SLASH_QEXP_C_NZ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[slash_qexp_c] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `laurent_coeffmap (rational_field,complex_ring) Cx
     (diamond_aut M d (ring_div (laurent_field rational_field)
        (int_series_c rational_field pf) (int_series_c rational_field pg)))
    IN ring_carrier(laurent_field complex_ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  REWRITE_TAC[ring_div] THEN RULE_ASSUM_TAC(REWRITE_RULE[ring_div]) THEN
  ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; FIELD_MUL_RINV;
               RING_MUL_RID; LAURENT_EMBED_QCOEFF_IN]);;

(* q-expansion of an embedded power series.                                   *)

let LAURENT_QEXPAND_LAURENT_EMBED = prove
 (`!(k:A ring) n (a:(1->num)->A).
     field k /\ ~(n = 0) /\ a IN ring_carrier(powser_ring k (:1))
     ==> laurent_qexpand k n (laurent_embed k a) =
         laurent_embed k (\m. if n divides m one then a (\v:1. m one DIV n)
                              else ring_0 k)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(MATCH_MP LRF_BASICS (ASSUME `field (k:A ring)`)) THEN STRIP_TAC THEN
  SUBGOAL_THEN `!s. s IN ring_carrier (powser_ring k (:1))
                    ==> laurent_embed (k:A ring) s IN ring_carrier
                      (laurent_field k)` ASSUME_TAC THENL
   [UNDISCH_TAC `ring_monomorphism(powser_ring k (:1),laurent_field k)
     (laurent_embed (k:A ring))` THEN
    SIMP_TAC[ring_monomorphism; ring_homomorphism; SUBSET; FORALL_IN_IMAGE]
      THEN MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(\m. if n divides m one then (a:(1->num)->A) (\v:1. m one DIV n)
         else ring_0 k) IN ring_carrier(powser_ring k (:1))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(a:(1->num)->A) IN ring_carrier(powser_ring k (:1))` THEN
    REWRITE_TAC[POWSER_RING; IN_ELIM_THM; SUBSET_UNIV; ring_powerseries;
                INFINITE; FINITE_MONOMIAL_VARS_1] THEN
    DISCH_TAC THEN GEN_TAC THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[RING_0];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPEC `k:A ring` LAURENT_COEFF_EQ) THEN
  ASM_SIMP_TAC[LAURENT_QEXPAND] THEN
  X_GEN_TAC `i:int` THEN ASM_SIMP_TAC[LAURENT_COEFF_EMBED; COEFF] THEN
  ASM_CASES_TAC `&0 <= i:int` THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `j:num` SUBST1_TAC o REWRITE_RULE[GSYM
     INT_OF_NUM_EXISTS]) THEN
    REWRITE_TAC[GSYM num_divides; INT_OF_NUM_DIV; NUM_OF_INT_OF_NUM; INT_POS]
      THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `q:int` SUBST_ALL_TAC o GEN_REWRITE_RULE I
      [int_divides]) THEN
    ASM_SIMP_TAC[MC_INT_DIV_LMUL] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM_SMT_TAC[INT_LE_MUL;
      INT_POS]]);;

(* q-coefficients of a dilated slashed form.                                  *)

let QCOEFF_SLASH_DILATE = prove
 (`!w l gm B (f:complex->complex).
     ~(l = 0) /\ gm IN group_carrier modular_group /\
         B IN group_carrier modular_group /\
     B$1$1 = gm$1$1 /\ B$1$2 = &l * gm$1$2 /\
     &l * B$2$1 = gm$2$1 /\ B$2$2 = gm$2$2 /\
     qexp1 (modular_slash (&w) B f)
     ==> qcoefficient (&1) (modular_slash (&w) gm (\z. f(Cx(&l) * z))) =
         qexpand l (qcoefficient (&1) (modular_slash (&w) B f))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`l:num`; `modular_slash (&w) B (f:complex->complex)`]
    QCOEFF_COMP_HECKE_DIAG_MATRIX) THEN
  ASM_REWRITE_TAC[MOEBIUS_HECKE_DIAG_MATRIX] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM(SPEC `w:num` SLASH_DILATE)] THEN
  SUBGOAL_THEN `&0 <
      ring_matrix_det integer_ring (ring_mat2 (&l) (&0) (&0) (&1):mat2) /\
                &0 < ring_matrix_det integer_ring (gm:mat2) /\
                    &0 <
                        ring_matrix_det integer_ring (B:mat2)` STRIP_ASSUME_TAC
                        THENL
   [ASM_SIMP_TAC[SL2Z_DET_POS] THEN
    REWRITE_TAC[INTEGER_MATRIX_DET_MAT2; INT_MUL_RID; INT_MUL_RZERO;
                INT_SUB_RZERO;
                INT_OF_NUM_LT] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_slash (&w) B (f:complex->complex) (Cx(&l) * z) =
    modular_slash (&w) (ring_mat2 (&l) (&0) (&0) (&1):mat2)
        (modular_slash (&w) B f)
        z`
  SUBST1_TAC THENL [SIMP_TAC[SLASH_DILATE]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM SLASH_MUL] THEN
  AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  UNDISCH_TAC `(B:mat2)$1$1 = (gm:mat2)$1$1` THEN
  UNDISCH_TAC `(B:mat2)$1$2 = &l * (gm:mat2)$1$2` THEN
  UNDISCH_TAC `&l * (B:mat2)$2$1 = (gm:mat2)$2$1` THEN
  UNDISCH_TAC `(B:mat2)$2$2 = (gm:mat2)$2$2` THEN
  SPEC_TAC(`B:mat2`,`B:mat2`) THEN SPEC_TAC(`gm:mat2`,`gm:mat2`) THEN
  REWRITE_TAC[FORALL_MAT2; RING_MAT2_COMPONENT;
              INTEGER_MATRIX_MUL_MAT2;
              MAT2_EQ] THEN
  REPEAT GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN SUBST1_TAC THEN REPEAT CONJ_TAC THEN CONV_TAC INT_RING);;

(* Stretching matrices of Gamma0(Mm) to Gamma0(M).                            *)

let GAMMA0_MUL_STRETCH = prove
 (`!M m A. A IN congruence_subgroup_0 (M * m)
           ==> ?B. B IN congruence_subgroup_0 M /\ B$1$1 = A$1$1 /\
                   B$1$2 = &m * A$1$2 /\
                   &m * B$2$1 = A$2$1 /\ B$2$2 = A$2$2`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `A:mat2` (cases "mat2")) THEN
  REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2; RING_MAT2_COMPONENT;
              GSYM INT_OF_NUM_MUL] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `q:int` SUBST_ALL_TAC o REWRITE_RULE[int_divides])) THEN
  EXISTS_TAC `(ring_mat2 a0 (&m * a1) (&M * q) a3:mat2)` THEN
  REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2; RING_MAT2_COMPONENT]
  THEN
  REPEAT CONJ_TAC THEN
  TRY(POP_ASSUM MP_TAC THEN CONV_TAC INT_RING THEN NO_TAC) THEN
  TRY(CONV_TAC INTEGER_RULE THEN NO_TAC) THEN CONV_TAC INT_RING);;

(* Laurent embedding of a dilated slashed form.                               *)

let LAURENT_EMBED_SLASH_DILATE = prove
 (`!w l gm B (f:complex->complex).
     ~(l = 0) /\ gm IN group_carrier modular_group /\
         B IN group_carrier modular_group /\
     B$1$1 = gm$1$1 /\ B$1$2 = &l * gm$1$2 /\
     &l * B$2$1 = gm$2$1 /\ B$2$2 = gm$2$2 /\
     qexp1 (modular_slash (&w) B f)
     ==> laurent_embed complex_ring
          (\n:1->num. qcoefficient (&1)
           (modular_slash (&w) gm (\z. f(Cx(&l) * z)))
           (n one)) =
         laurent_qexpand complex_ring l
          (laurent_embed complex_ring
            (\n:1->num. qcoefficient (&1) (modular_slash (&w) B f) (n one)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`w:num`; `l:num`; `gm:mat2`; `B:mat2`; `f:complex->complex`]
    QCOEFF_SLASH_DILATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`complex_ring`; `l:num`;
    `\n:1->num. qcoefficient (&1) (modular_slash (&w) B (f:complex->complex))
        (n one)`]
    LAURENT_QEXPAND_LAURENT_EMBED) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN
    REWRITE_TAC[POWSER_RING; IN_ELIM_THM; SUBSET_UNIV; ring_powerseries;
                COMPLEX_RING_CLAUSES; IN_UNIV; INFINITE;
                FINITE_MONOMIAL_VARS_1];
    DISCH_THEN SUBST1_TAC] THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  SIMP_TAC[qexpand; COMPLEX_RING_CLAUSES]);;

(* The q-expansion map has trivial kernel.                                    *)

let LAURENT_QEXPAND_EQ_0 = prove
 (`!(k:A ring) n z.
     field k /\ ~(n = 0) /\ z IN ring_carrier(laurent_field k)
     ==> (laurent_qexpand k n z = ring_0 (laurent_field k) <=>
          z = ring_0 (laurent_field k))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(laurent_field (k:A ring))` ASSUME_TAC THENL
   [ASM_MESON_TAC[LAURENT_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`laurent_field (k:A ring)`; `laurent_field (k:A ring)`;
                 `laurent_qexpand (k:A ring) n`]
    FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND] THEN STRIP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `ring_1 (laurent_field (k:A ring))`) THEN
    MP_TAC(ISPECL [`laurent_field (k:A ring)`; `laurent_field (k:A ring)`;
                   `laurent_qexpand (k:A ring) n`] RING_HOMOMORPHISM_1) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND; RING_1] THEN
    ASM_MESON_TAC[FIELD_NONTRIVIAL];
    FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[ring_monomorphism]) THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`laurent_field (k:A ring)`; `laurent_field (k:A ring)`;
                   `laurent_qexpand (k:A ring) n`] RING_HOMOMORPHISM_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    EQ_TAC THEN ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[RING_0]]);;

(* The slash automorphism commutes with q-expansion along m against the       *)
(* diamond automorphism.                                                      *)

let SLASH_AUT_QEXPAND_DIAMOND_AUT_X1 =
  (* local copy of RING_HOMOMORPHISM_RATIONAL_COMPLEX_CX, *)
  (* FLT/modcurve_unitseries.ml *)
  let cxhom = prove
   (`ring_homomorphism(rational_field,complex_ring) Cx`,
    REWRITE_TAC[ring_homomorphism; RATIONAL_FIELD_CLAUSES;
                COMPLEX_RING_CLAUSES; SUBSET; IN_UNIV;
                CX_NEG; CX_ADD; CX_MUL]) in
  prove
 (`!M m d gm (sg:(((1->num)->real)#((1->num)->real)->bool)->
                 (((1->num)->real)#((1->num)->real)->bool)).
     ~(M = 0) /\ ~(m = 0) /\ coprime(d,M) /\
         gm IN congruence_subgroup_0 (M * m) /\
     (gm$1$1 == &d) (mod &M) /\
     sg IN group_carrier(galois_group(rational_field,
              qexp_function_field_c rational_field
               (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * m)))
              (laurent_const rational_field)) /\
     (!w f g pf pg.
        modular_form w
            (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * m)) f /\
        modular_form w
            (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * m)) g /\
        is_integral_qexp f pf /\ is_integral_qexp g pg /\
        ~(int_series_c rational_field pg =
          ring_0 (laurent_field rational_field))
        ==> laurent_coeffmap (rational_field,complex_ring) Cx
             (sg (ring_div (laurent_field rational_field)
                   (int_series_c rational_field pf)
                   (int_series_c rational_field pg))) =
            ring_div (laurent_field complex_ring)
             (laurent_embed complex_ring
               (\m:1->num. qcoefficient (&1) (modular_slash (&w) gm f)
                (m one)))
             (laurent_embed complex_ring
               (\m:1->num. qcoefficient (&1) (modular_slash (&w) gm g)
                (m one))))
     ==> !y. y IN ring_carrier(x1_function_field M)
             ==> sg (laurent_qexpand rational_field m y) =
                 laurent_qexpand rational_field m (diamond_aut M d y)`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 6 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(LABEL_TAC "sgf") THEN
  MP_TAC(SPECL [`M:num`; `d:num`] EXISTS_IS_DIAMOND_AUT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `diamond_aut M d IN group_carrier(galois_group(rational_field,
       x1_function_field M) (laurent_const rational_field)) /\
    is_diamond_aut M d (diamond_aut M d)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[diamond_aut] THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(ACCEPT_TAC o SELECT_RULE);
    ALL_TAC] THEN
  SUBGOAL_THEN `(gm:mat2) IN congruence_subgroup_0 M /\
      gm IN group_carrier modular_group` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[GAMMA0_MONO; SUBSET; DIVIDES_RMUL; DIVIDES_REFL;
                  GAMMA0_IN_SL2Z];
    ALL_TAC] THEN
  MP_TAC(SPECL [`M:num`; `m:num`; `gm:mat2`] GAMMA0_MUL_STRETCH) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:mat2` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(B:mat2) IN group_carrier modular_group /\
      (B$1$1 == &d) (mod &M)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[GAMMA0_IN_SL2Z]; ALL_TAC] THEN
  SUBGOAL_THEN `field(laurent_field complex_ring) /\
                field(laurent_field rational_field)` STRIP_ASSUME_TAC THENL
   [MESON_TAC[LAURENT_FIELD; FIELD_COMPLEX_RING; FIELD_RATIONAL_FIELD];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GALOIS_GROUP; IN_ELIM_THM; x1_function_field;
                              x1_function_field_c; ring_automorphism]) THEN
  REWRITE_TAC[x1_function_field; x1_function_field_c] THEN
  SUBGOAL_THEN
   `ring_homomorphism(qexp_function_field_c rational_field
       (congruence_subgroup_1 M INTER
        congruence_subgroup_0 (M * m)),laurent_field rational_field) sg /\
    ring_homomorphism(qexp_function_field_c rational_field
                      (congruence_subgroup_1 M),
       qexp_function_field_c rational_field (congruence_subgroup_1 M))
           (diamond_aut M d)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM] THEN
    REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_SUBFIELD_GENERATED_RESTRICT THEN
    EXISTS_TAC `IMAGE (laurent_const rational_field)
                  (ring_carrier rational_field) UNION
                int_form_ratios_c rational_field
                  (congruence_subgroup_1 M INTER
                   congruence_subgroup_0 (M * m))` THEN
    REWRITE_TAC[GSYM QEXP_FUNCTION_FIELD_C; SUBSET_REFL] THEN
    ASM_SIMP_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!A. A IN congruence_subgroup_1 M INTER congruence_subgroup_0 (M * m)
        ==> ?B. B IN congruence_subgroup_1 M /\ B$1$1 = A$1$1 /\
                B$1$2 = &m * A$1$2 /\
                &m * B$2$1 = A$2$1 /\ B$2$2 = A$2$2`
  ASSUME_TAC THENL
   [X_GEN_TAC `A:mat2` THEN DISCH_TAC THEN
    MATCH_MP_TAC GAMMA1_INTER_GAMMA0_STRETCH THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `congruence_subgroup_1 M SUBSET group_carrier modular_group /\
                congruence_subgroup_1 M INTER
                    congruence_subgroup_0 (M * m) SUBSET
                        group_carrier modular_group` STRIP_ASSUME_TAC
  THENL [MESON_TAC[GAMMA1_SUBSET_SL2Z; INTER_SUBSET; SUBSET_TRANS];
         ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (laurent_qexpand rational_field m)
      (ring_carrier(qexp_function_field_c rational_field
                    (congruence_subgroup_1 M))) SUBSET
    ring_carrier(qexp_function_field_c rational_field
      (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * m)))`
      ASSUME_TAC THENL
   [MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_QEXPAND_SUBSET THEN
    ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; CONGRUENCE_SUBGROUP_1_TRANSLATION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(qexp_function_field_c rational_field
                      (congruence_subgroup_1 M),
      laurent_field rational_field) (laurent_qexpand rational_field m)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`laurent_qexpand rational_field m`;
      `laurent_field rational_field`; `laurent_field rational_field`;
      `ring_carrier(qexp_function_field_c rational_field
                    (congruence_subgroup_1 M))`]
      RING_HOMOMORPHISM_FROM_SUBRING_GENERATED) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND; FIELD_RATIONAL_FIELD] THEN
    REWRITE_TAC[QEXP_FUNCTION_FIELD_C; SUBRING_GENERATED_BY_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(qexp_function_field_c rational_field
                      (congruence_subgroup_1 M),
      qexp_function_field_c rational_field
          (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * m)))
      (laurent_qexpand rational_field m)` ASSUME_TAC THENL
   [MP_TAC(ISPECL
           [`qexp_function_field_c rational_field (congruence_subgroup_1 M)`;
      `laurent_field rational_field`;
      `ring_carrier(qexp_function_field_c rational_field
         (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * m)))`;
      `laurent_qexpand rational_field m`] RING_HOMOMORPHISM_INTO_SUBRING) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[QEXP_FUNCTION_FIELD_C; SUBRING_GENERATED_BY_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(qexp_function_field_c rational_field
                      (congruence_subgroup_1 M),
      laurent_field rational_field) (sg o laurent_qexpand rational_field m) /\
    ring_homomorphism(qexp_function_field_c rational_field
                      (congruence_subgroup_1 M),
      laurent_field rational_field)
      (laurent_qexpand rational_field m o diamond_aut M d)`
  (STRIP_ASSUME_TAC o REWRITE_RULE[o_DEF]) THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THENL
     [EXISTS_TAC `qexp_function_field_c rational_field
                   (congruence_subgroup_1 M INTER
                    congruence_subgroup_0 (M * m))`;
      EXISTS_TAC `qexp_function_field_c rational_field
          (congruence_subgroup_1 M)`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
  MATCH_MP_TAC RING_HOMOMORPHISMS_EQ_ON_SUBFIELD_GENERATED THEN
  EXISTS_TAC `laurent_field rational_field` THEN
  REWRITE_TAC[GSYM QEXP_FUNCTION_FIELD_C] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[IN_UNION; IN_IMAGE; INT_FORM_RATIOS_C; IN_ELIM_THM; o_THM] THEN
  X_GEN_TAC `x:((1->num)->real)#((1->num)->real)->bool` THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THENL
   [ASM_SIMP_TAC[LAURENT_QEXPAND_CONST; FIELD_RATIONAL_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`rational_field`; `m:num`; `pf:(1->num)->int`;
                 `pg:(1->num)->int`] LAURENT_QEXPAND_DIV_INT_SERIES_C) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_div (laurent_field rational_field) (int_series_c rational_field pf)
      (int_series_c rational_field pg) IN
    ring_carrier(qexp_function_field_c rational_field
                 (congruence_subgroup_1 M))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `congruence_subgroup_1 M`]
      QEXP_FUNCTION_FIELD_C_INT_FORM_RATIOS) THEN
    REWRITE_TAC[FIELD_RATIONAL_FIELD; SUBSET; INT_FORM_RATIOS_C;
                IN_ELIM_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`w:num`; `f:complex->complex`;
      `g:complex->complex`; `pf:(1->num)->int`; `pg:(1->num)->int`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_form w
       (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * m))
      (\z. (f:complex->complex)(Cx(&m) * z)) /\
    modular_form w
        (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * m))
      (\z. (g:complex->complex)(Cx(&m) * z)) /\
    is_integral_qexp (\z. (f:complex->complex)(Cx(&m) * z))
     (\n. if m divides n one then (pf:(1->num)->int) (\v:1. n one DIV m)
          else &0) /\
    is_integral_qexp (\z. (g:complex->complex)(Cx(&m) * z))
     (\n. if m divides n one then (pg:(1->num)->int) (\v:1. n one DIV m)
          else &0)` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL
             [`w:num`; `congruence_subgroup_1 M`; `congruence_subgroup_1 M
              INTER congruence_subgroup_0 (M * m)`;
                     `m:num`; `f:complex->complex`]
        MODULAR_FORM_DILATE_STRETCH) THEN ASM_SIMP_TAC[];
      MP_TAC(ISPECL
             [`w:num`; `congruence_subgroup_1 M`; `congruence_subgroup_1 M
              INTER congruence_subgroup_0 (M * m)`;
                     `m:num`; `g:complex->complex`]
        MODULAR_FORM_DILATE_STRETCH) THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC IS_INTEGRAL_QEXP_DILATE THEN
      MAP_EVERY EXISTS_TAC [`w:num`; `congruence_subgroup_1 M`] THEN
      ASM_REWRITE_TAC[CONGRUENCE_SUBGROUP_1_TRANSLATION];
      MATCH_MP_TAC IS_INTEGRAL_QEXP_DILATE THEN
      MAP_EVERY EXISTS_TAC [`w:num`; `congruence_subgroup_1 M`] THEN
      ASM_REWRITE_TAC[CONGRUENCE_SUBGROUP_1_TRANSLATION]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_div (laurent_field rational_field)
     (int_series_c rational_field
       (\n. if m divides n one then (pf:(1->num)->int) (\v:1. n one DIV m)
            else &0))
     (int_series_c rational_field
       (\n. if m divides n one then (pg:(1->num)->int) (\v:1. n one DIV m)
            else &0)) IN
    ring_carrier(qexp_function_field_c rational_field
                  (congruence_subgroup_1 M INTER
                   congruence_subgroup_0 (M * m)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
           [`rational_field`; `congruence_subgroup_1 M INTER
            congruence_subgroup_0 (M * m)`]
      QEXP_FUNCTION_FIELD_C_INT_FORM_RATIOS) THEN
    REWRITE_TAC[FIELD_RATIONAL_FIELD; SUBSET; INT_FORM_RATIOS_C;
                IN_ELIM_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`w:num`; `\z. (f:complex->complex)(Cx(&m) * z)`;
      `\z. (g:complex->complex)(Cx(&m) * z)`;
      `\n. if m divides n one then (pf:(1->num)->int) (\v:1. n one DIV m)
           else &0`;
      `\n. if m divides n one then (pg:(1->num)->int) (\v:1. n one DIV m)
           else &0`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(qexp_function_field_c rational_field
                      (congruence_subgroup_1 M),
      laurent_field rational_field) (diamond_aut M d)` ASSUME_TAC THENL
   [REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_SUBFIELD_GENERATED_RESTRICT THEN
    EXISTS_TAC `IMAGE (laurent_const rational_field)
                  (ring_carrier rational_field) UNION
                int_form_ratios_c rational_field (congruence_subgroup_1 M)`
                THEN
    REWRITE_TAC[GSYM QEXP_FUNCTION_FIELD_C; SUBSET_REFL] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `diamond_aut M d (ring_div (laurent_field rational_field)
      (int_series_c rational_field pf) (int_series_c rational_field pg)) IN
      ring_carrier(laurent_field rational_field) /\
    diamond_aut M d (ring_div (laurent_field rational_field)
      (int_series_c rational_field pf) (int_series_c rational_field pg)) IN
      ring_carrier(qexp_function_field_c rational_field
                   (congruence_subgroup_1 M))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `qexp_function_field_c rational_field (congruence_subgroup_1 M)`
    THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(laurent_field rational_field,laurent_field complex_ring)
      (laurent_coeffmap (rational_field,complex_ring) Cx)` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_LAURENT_COEFFMAP THEN
    REWRITE_TAC[FIELD_RATIONAL_FIELD; FIELD_COMPLEX_RING; cxhom];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rational_field`; `complex_ring`; `Cx`]
    LAURENT_COEFFMAP_INJECTIVE) THEN
  REWRITE_TAC[FIELD_RATIONAL_FIELD; FIELD_COMPLEX_RING; cxhom] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `qexp_function_field_c rational_field
                  (congruence_subgroup_1 M INTER
                   congruence_subgroup_0 (M * m))` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `qexp_function_field_c rational_field (congruence_subgroup_1 M)`
    THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "sgf" (MP_TAC o SPECL [`w:num`;
    `\z. (f:complex->complex)(Cx(&m) * z)`;
    `\z. (g:complex->complex)(Cx(&m) * z)`;
    `\n. if m divides n one then (pf:(1->num)->int) (\v:1. n one DIV m)
         else &0`;
    `\n. if m divides n one then (pg:(1->num)->int) (\v:1. n one DIV m)
         else &0`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`rational_field`; `complex_ring`; `Cx`; `m:num`;
    `diamond_aut M d (ring_div (laurent_field rational_field)
       (int_series_c rational_field pf) (int_series_c rational_field pg))`]
    LAURENT_COEFFMAP_QEXPAND) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; FIELD_COMPLEX_RING; cxhom] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `qexp1 (modular_slash (&w) B (f:complex->complex)) /\
                qexp1 (modular_slash (&w) B (g:complex->complex))`
                STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC QEXP1_MODULAR_FORM_TPOW THEN
    MAP_EVERY EXISTS_TAC [`w:num`; `congruence_subgroup_1 M`] THEN
    REWRITE_TAC[CONGRUENCE_SUBGROUP_1_TRANSLATION] THEN
    MATCH_MP_TAC MODULAR_FORM_SLASH_GAMMA0 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`w:num`; `m:num`; `gm:mat2`; `B:mat2`; `f:complex->complex`]
    LAURENT_EMBED_SLASH_DILATE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPECL [`w:num`; `m:num`; `gm:mat2`; `B:mat2`; `g:complex->complex`]
    LAURENT_EMBED_SLASH_DILATE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  UNDISCH_TAC `is_diamond_aut M d (diamond_aut M d)` THEN
  REWRITE_TAC[is_diamond_aut] THEN
  DISCH_THEN(MP_TAC o SPECL [`w:num`; `f:complex->complex`;
    `g:complex->complex`; `pf:(1->num)->int`; `pg:(1->num)->int`;
    `B:mat2`] o CONJUNCT2) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[slash_qexp_c] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`w:num`; `M:num`; `g:complex->complex`; `pg:(1->num)->int`;
                 `B:mat2`] SLASH_QEXP_C_NZ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[slash_qexp_c] THEN DISCH_TAC THEN
  ABBREV_TAC `c = laurent_coeffmap (rational_field,complex_ring) Cx
     (diamond_aut M d (ring_div (laurent_field rational_field)
        (int_series_c rational_field pf) (int_series_c rational_field pg)))`
            THEN
  ABBREV_TAC `e = laurent_embed complex_ring
     (\n:1->num. qcoefficient (&1) (modular_slash (&w) B (g:complex->complex))
      (n one))` THEN
  SUBGOAL_THEN `c IN ring_carrier(laurent_field complex_ring) /\
                e IN ring_carrier(laurent_field complex_ring)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["c"; "e"] THEN
    REWRITE_TAC[LAURENT_EMBED_QCOEFF_IN] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `laurent_field rational_field` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(laurent_field complex_ring,laurent_field complex_ring)
      (laurent_qexpand complex_ring m)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND; FIELD_COMPLEX_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(laurent_qexpand complex_ring m e = ring_0 (laurent_field complex_ring))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[LAURENT_QEXPAND_EQ_0; FIELD_COMPLEX_RING]; ALL_TAC] THEN
  ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL (ASSUME
   `ring_homomorphism(laurent_field complex_ring,laurent_field complex_ring)
      (laurent_qexpand complex_ring m)`)] THEN
  SUBGOAL_THEN
   `laurent_qexpand complex_ring m c IN ring_carrier(laurent_field
       complex_ring) /\
    laurent_qexpand complex_ring m e IN ring_carrier(laurent_field
        complex_ring)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `laurent_field complex_ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ring_div; GSYM RING_MUL_ASSOC; RING_INV; FIELD_MUL_RINV;
               RING_MUL_RID]);;

(* Galois group elements from ring isomorphisms fixing the base.              *)

let GALOIS_GROUP_OF_RING_ISOMORPHISM = prove
 (`!(k:A ring) (r:B ring) h s.
     ring_isomorphism(r,r) s /\ (!c. c IN ring_carrier k ==> s(h c) = h c)
     ==> (\x. if x IN ring_carrier r then s x else x) IN
         group_carrier(galois_group(k,r) h) /\
         (!x. x IN ring_carrier r
              ==> (\x. if x IN ring_carrier r then s x else x) x = s x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM; ring_automorphism] THEN
  SIMP_TAC[] THEN REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `ring_isomorphism(r:B ring,r) s` THEN
    REWRITE_TAC[ring_isomorphism] THEN
    DISCH_THEN(X_CHOOSE_TAC `s':B->B`) THEN
    MATCH_MP_TAC PERMUTES_BIJECTIONS THEN
    EXISTS_TAC `\x:B. if x IN ring_carrier r then s' x else x` THEN
    REWRITE_TAC[] THEN
    POP_ASSUM(MP_TAC o REWRITE_RULE[ring_isomorphisms;
      RING_HOMOMORPHISM]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN STRIP_TAC THEN
    REPEAT CONJ_TAC THEN X_GEN_TAC `x:B` THEN
    REPEAT COND_CASES_TAC THEN ASM_SMT_TAC[];
    MATCH_MP_TAC RING_ISOMORPHISM_EQ THEN EXISTS_TAC `s:B->B` THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `c:A` THEN DISCH_TAC THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[]]);;

(* Base change of an automorphism of a rational q-expansion function field.   *)

let QEXP_FUNCTION_FIELD_C_BASE_CHANGE_AUT_EXISTS = prove
 (`!(l:B ring) (h:real->B) G
    (s:(((1->num)->real)#((1->num)->real)->bool)->
       (((1->num)->real)#((1->num)->real)->bool)).
     field l /\ ring_homomorphism(rational_field,l) h /\
     s IN group_carrier(galois_group(rational_field,
             qexp_function_field_c rational_field G)
             (laurent_const rational_field))
     ==> ?tau. tau IN group_carrier(galois_group(l,
                 laurent_base_change (rational_field,l) h
                   (qexp_function_field_c rational_field G))
                 (laurent_const l)) /\
               is_base_change_aut_of l h
                 (qexp_function_field_c rational_field G) s tau`,
  REPEAT STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GALOIS_GROUP; IN_ELIM_THM; ring_automorphism])
      THEN
  SUBGOAL_THEN `field(laurent_field rational_field) /\
                field(laurent_field (l:B ring))` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[LAURENT_FIELD; FIELD_RATIONAL_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `h:real->B`;
    `qexp_function_field_c rational_field G`;
    `s:(((1->num)->real)#((1->num)->real)->bool)->
       (((1->num)->real)#((1->num)->real)->bool)`]
    LAURENT_BASE_CHANGE_AUTOMORPHISM_COVER) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[QEXP_FUNCTION_FIELD_C; SUBRING_GENERATED_BY_SUBFIELD_GENERATED;
                SUBFIELD_SUBFIELD_GENERATED_EQ] THEN
    ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED] THEN
    REWRITE_TAC[GSYM QEXP_FUNCTION_FIELD_C] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `taub:(((1->num)->B)#((1->num)->B)->bool)->
                                 (((1->num)->B)#((1->num)->B)->bool)`
    STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`l:B ring`;
    `laurent_base_change (rational_field,l) (h:real->B)
       (qexp_function_field_c rational_field G)`;
    `laurent_const (l:B ring)`;
    `taub:(((1->num)->B)#((1->num)->B)->bool)->
          (((1->num)->B)#((1->num)->B)->bool)`]
    GALOIS_GROUP_OF_RING_ISOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EXISTS_TAC `\x. if x IN ring_carrier(laurent_base_change (rational_field,l)
                    (h:real->B) (qexp_function_field_c rational_field G))
                  then taub x else x` THEN
  ASM_REWRITE_TAC[is_base_change_aut_of] THEN
  X_GEN_TAC `y:((1->num)->real)#((1->num)->real)->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `laurent_coeffmap (rational_field,l) (h:real->B) y IN
    ring_carrier(laurent_base_change (rational_field,l) h
                   (qexp_function_field_c rational_field G))`
  ASSUME_TAC THENL
   [REWRITE_TAC[laurent_base_change] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN
    REWRITE_TAC[IN_UNION; UNION_SUBSET; SUBSET; FORALL_IN_IMAGE] THEN
    SUBGOAL_THEN
     `ring_homomorphism(laurent_field rational_field,laurent_field l)
        (laurent_coeffmap (rational_field,l) (h:real->B)) /\
      ring_carrier(qexp_function_field_c rational_field G) SUBSET
      ring_carrier(laurent_field rational_field)` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_COEFFMAP; FIELD_RATIONAL_FIELD]
         THEN
      REWRITE_TAC[QEXP_FUNCTION_FIELD_C;
                  RING_CARRIER_SUBFIELD_GENERATED_SUBSET];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[LAURENT_CONST];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `laurent_field rational_field` THEN ASM SET_TAC[];
      DISJ2_TAC THEN REWRITE_TAC[IN_IMAGE] THEN ASM_SMT_TAC[]];
    ASM_SIMP_TAC[]]);;

(* Base changes of automorphisms agreeing on a smaller field agree there.     *)

let BASE_CHANGE_AUT_EQ_ON_SUBFIELD = prove
 (`!(l:B ring) (h:real->B) G G'
    (s0:(((1->num)->real)#((1->num)->real)->bool)->
        (((1->num)->real)#((1->num)->real)->bool)) sg
    (sb:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->B)#((1->num)->B)->bool)) tb.
     field l /\ G' SUBSET G /\
     (!y. y IN ring_carrier(qexp_function_field_c rational_field G)
          ==> sg y = s0 y) /\
     sb IN group_carrier(galois_group(l,laurent_base_change (rational_field,l)
             h (qexp_function_field_c rational_field G)) (laurent_const l)) /\
     tb IN group_carrier(galois_group(l,laurent_base_change (rational_field,l)
             h (qexp_function_field_c rational_field G')) (laurent_const l)) /\
     is_base_change_aut_of l h (qexp_function_field_c rational_field G) s0 sb /\
     is_base_change_aut_of l h (qexp_function_field_c rational_field G') sg tb
     ==> !x. x IN ring_carrier(laurent_base_change (rational_field,l) h
                                (qexp_function_field_c rational_field G))
             ==> sb x = tb x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GALOIS_GROUP; IN_ELIM_THM; ring_automorphism;
                              is_base_change_aut_of]) THEN
  SUBGOAL_THEN
   `ring_carrier(qexp_function_field_c rational_field G) SUBSET
    ring_carrier(qexp_function_field_c rational_field G')` ASSUME_TAC THENL
   [MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_MONO THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(laurent_base_change (rational_field,l:B ring) (h:real->B)
      (qexp_function_field_c rational_field G)) SUBSET
    ring_carrier(laurent_base_change (rational_field,l) h
      (qexp_function_field_c rational_field G'))` ASSUME_TAC THENL
   [REWRITE_TAC[laurent_base_change] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_MONO THEN ASM SET_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[laurent_base_change] THEN
  MATCH_MP_TAC RING_HOMOMORPHISMS_EQ_ON_SUBFIELD_GENERATED THEN
  EXISTS_TAC `laurent_field (l:B ring)` THEN
  ASM_SIMP_TAC[LAURENT_FIELD] THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_SUBFIELD_GENERATED_RESTRICT THEN
    EXISTS_TAC `IMAGE (laurent_const (l:B ring)) (ring_carrier l) UNION
                IMAGE (laurent_coeffmap (rational_field,l) (h:real->B))
                  (ring_carrier(qexp_function_field_c rational_field G))` THEN
    REWRITE_TAC[GSYM laurent_base_change; SUBSET_REFL] THEN
    ASM_SIMP_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_SUBFIELD_GENERATED_RESTRICT THEN
    EXISTS_TAC `IMAGE (laurent_const (l:B ring)) (ring_carrier l) UNION
                IMAGE (laurent_coeffmap (rational_field,l) (h:real->B))
                  (ring_carrier(qexp_function_field_c rational_field G'))` THEN
    REWRITE_TAC[GSYM laurent_base_change] THEN
    ASM_SIMP_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  REWRITE_TAC[IN_UNION; IN_IMAGE] THEN
  X_GEN_TAC `x:((1->num)->B)#((1->num)->B)->bool` THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THENL
   [ASM_SIMP_TAC[];
    SUBGOAL_THEN `x' IN ring_carrier(qexp_function_field_c rational_field G')`
    ASSUME_TAC THENL [ASM SET_TAC[]; ASM_SIMP_TAC[]]]);;

(* Base-changed automorphisms intertwine the q-expansion maps.                *)

let BASE_CHANGE_AUT_QEXPAND_INTERTWINE = prove
 (`!(l:B ring) (h:real->B)
    (f0:(((1->num)->real)#((1->num)->real)->bool)ring)
    (f1:(((1->num)->real)#((1->num)->real)->bool)ring) n s0 s1
    (sb:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->B)#((1->num)->B)->bool)) tb.
     field l /\ ring_homomorphism(rational_field,l) h /\ ~(n = 0) /\
     ring_carrier f0 SUBSET ring_carrier(laurent_field rational_field) /\
     ring_carrier f1 SUBSET ring_carrier(laurent_field rational_field) /\
     (!y. y IN ring_carrier f0 ==> s0 y IN ring_carrier f0) /\
     (!y. y IN ring_carrier f0
          ==> laurent_qexpand rational_field n y IN ring_carrier f1) /\
     (!y. y IN ring_carrier f0
          ==> s1(laurent_qexpand rational_field n y) =
              laurent_qexpand rational_field n (s0 y)) /\
     sb IN group_carrier(galois_group(l,laurent_base_change (rational_field,l)
             h f0) (laurent_const l)) /\
     tb IN group_carrier(galois_group(l,laurent_base_change (rational_field,l)
             h f1) (laurent_const l)) /\
     is_base_change_aut_of l h f0 s0 sb /\
     is_base_change_aut_of l h f1 s1 tb
     ==> !x. x IN ring_carrier(laurent_base_change (rational_field,l) h f0)
             ==> laurent_qexpand l n (sb x) = tb(laurent_qexpand l n x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GALOIS_GROUP; IN_ELIM_THM; ring_automorphism;
                              is_base_change_aut_of]) THEN
  SUBGOAL_THEN
   `ring_homomorphism(laurent_base_change (rational_field,l) h f0,
                      laurent_field l) (sb:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->B)#((1->num)->B)->bool)) /\
    ring_homomorphism(laurent_base_change (rational_field,l) h f1,
                      laurent_field l) (tb:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->B)#((1->num)->B)->bool))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[laurent_base_change] THEN CONJ_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_SUBFIELD_GENERATED_RESTRICT THENL
     [EXISTS_TAC `IMAGE (laurent_const (l:B ring)) (ring_carrier l) UNION
                  IMAGE (laurent_coeffmap (rational_field,l) (h:real->B))
                    (ring_carrier f0)`;
      EXISTS_TAC `IMAGE (laurent_const (l:B ring)) (ring_carrier l) UNION
                  IMAGE (laurent_coeffmap (rational_field,l) (h:real->B))
                    (ring_carrier f1)`] THEN
    REWRITE_TAC[GSYM laurent_base_change; SUBSET_REFL] THEN
    ASM_SIMP_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(laurent_base_change (rational_field,l) (h:real->B) f0,
      laurent_field l) (laurent_qexpand l n)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`laurent_qexpand (l:B ring) n`; `laurent_field (l:B ring)`;
      `laurent_field (l:B ring)`;
      `ring_carrier(laurent_base_change (rational_field,l) (h:real->B) f0)`]
      RING_HOMOMORPHISM_FROM_SUBRING_GENERATED) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND] THEN
    REWRITE_TAC[laurent_base_change; SUBRING_GENERATED_BY_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(laurent_base_change (rational_field,l) (h:real->B) f0,
      laurent_base_change (rational_field,l) h f1) (laurent_qexpand l n)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`laurent_base_change (rational_field,l) (h:real->B) f0`;
      `laurent_field (l:B ring)`;
      `ring_carrier(laurent_base_change (rational_field,l) (h:real->B) f1)`;
      `laurent_qexpand (l:B ring) n`] RING_HOMOMORPHISM_INTO_SUBRING) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC LAURENT_BASE_CHANGE_QEXPAND THEN
      EXISTS_TAC `f0:(((1->num)->real)#((1->num)->real)->bool)ring` THEN
      ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD];
      REWRITE_TAC[laurent_base_change;
          SUBRING_GENERATED_BY_SUBFIELD_GENERATED]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(laurent_base_change (rational_field,l) (h:real->B) f0,
      laurent_field l) (laurent_qexpand l n o sb) /\
    ring_homomorphism(laurent_base_change (rational_field,l) (h:real->B) f0,
      laurent_field l) (tb o laurent_qexpand l n)`
  (STRIP_ASSUME_TAC o REWRITE_RULE[o_DEF]) THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THENL
     [EXISTS_TAC `laurent_field (l:B ring)`;
      EXISTS_TAC `laurent_base_change (rational_field,l) (h:real->B) f1`] THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND];
    ALL_TAC] THEN
  REWRITE_TAC[laurent_base_change] THEN
  MATCH_MP_TAC RING_HOMOMORPHISMS_EQ_ON_SUBFIELD_GENERATED THEN
  EXISTS_TAC `laurent_field (l:B ring)` THEN
  REWRITE_TAC[GSYM laurent_base_change] THEN ASM_SIMP_TAC[LAURENT_FIELD] THEN
  REWRITE_TAC[IN_UNION; IN_IMAGE] THEN
  X_GEN_TAC `x:((1->num)->B)#((1->num)->B)->bool` THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THENL
   [ASM_SIMP_TAC[LAURENT_QEXPAND_CONST]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `(x':((1->num)->real)#((1->num)->real)->bool) IN
      ring_carrier(laurent_field rational_field) /\
    s0 x' IN ring_carrier(laurent_field rational_field)`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`rational_field`; `l:B ring`; `h:real->B`; `n:num`;
    `x':((1->num)->real)#((1->num)->real)->bool`] LAURENT_COEFFMAP_QEXPAND) THEN
  MP_TAC(ISPECL [`rational_field`; `l:B ring`; `h:real->B`; `n:num`;
    `(s0:(((1->num)->real)#((1->num)->real)->bool)->
         (((1->num)->real)#((1->num)->real)->bool)) x'`]
    LAURENT_COEFFMAP_QEXPAND) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN
  REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN ASM_SIMP_TAC[]);;

(* The base change of the identity is the identity.                           *)

let BASE_CHANGE_AUT_I = prove
 (`!(l:B ring) (h:real->B) f0. field l ==> base_change_aut l h f0 I = I`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[base_change_aut] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SELECT_RULE) THEN STRIP_TAC THEN
  MATCH_MP_TAC BASE_CHANGE_AUT_UNIQUE THEN
  MAP_EVERY EXISTS_TAC [`l:B ring`; `h:real->B`;
    `f0:(((1->num)->real)#((1->num)->real)->bool)ring`;
    `I:(((1->num)->real)#((1->num)->real)->bool)->
       (((1->num)->real)#((1->num)->real)->bool)`] THEN
  ASM_REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM; PERMUTES_I; RING_AUTOMORPHISM_I;
                  I_THM; is_base_change_aut_of]);;

(* The diamond automorphism lies in the Galois group.                         *)

let DIAMOND_AUT_IN_GALOIS_GROUP = prove
 (`!M d. diamond_aut M d IN
         group_carrier(galois_group(rational_field,x1_function_field M)
                       (laurent_const rational_field))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[diamond_aut] THEN COND_CASES_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SELECT_RULE) THEN SIMP_TAC[];
    REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM; PERMUTES_I; RING_AUTOMORPHISM_I;
                I_THM]]);;

(* The base change automorphism of a rational q-expansion function field and  *)
(* its defining property.                                                     *)

let BASE_CHANGE_AUT_QEXP_FUNCTION_FIELD_C = prove
 (`!(l:B ring) (h:real->B) G
    (s:(((1->num)->real)#((1->num)->real)->bool)->
       (((1->num)->real)#((1->num)->real)->bool)).
     field l /\ ring_homomorphism(rational_field,l) h /\
     s IN group_carrier(galois_group(rational_field,
            qexp_function_field_c rational_field G)
            (laurent_const rational_field))
     ==> base_change_aut l h (qexp_function_field_c rational_field G) s IN
         group_carrier(galois_group(l,laurent_base_change (rational_field,l) h
            (qexp_function_field_c rational_field G)) (laurent_const l)) /\
         is_base_change_aut_of l h (qexp_function_field_c rational_field G) s
          (base_change_aut l h (qexp_function_field_c rational_field G) s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[base_change_aut] THEN
  MP_TAC(ISPECL [`l:B ring`; `h:real->B`; `G:mat2->bool`;
    `s:(((1->num)->real)#((1->num)->real)->bool)->
       (((1->num)->real)#((1->num)->real)->bool)`]
    QEXP_FUNCTION_FIELD_C_BASE_CHANGE_AUT_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SELECT_RULE) THEN SIMP_TAC[]);;

(* One automorphism of the base-changed function field of X_1(M) INTER       *)
(* X_0(Mm) intertwines both Hecke embeddings with the base-changed diamond   *)
(* automorphism.                                                             *)

let EXISTS_ALG_EQUIV_INTERTWINES_ALONG_DIAMOND_AUT_BAR = prove
 (`!(k:B ring) (h:real->B) M m d.
     field k /\ ring_homomorphism(rational_field,k) h /\
     ~(M = 0) /\ ~(m = 0)
     ==> ?tb. tb IN group_carrier(galois_group(k,laurent_base_change
                  (rational_field,k) h
                  (x1x0_function_field_c rational_field M (M * m)))
                  (laurent_const k)) /\
              (!x. x IN ring_carrier(x1_function_field_bar k h M)
                   ==> hecke_alpha_one_bar k M m (diamond_aut_bar k h M d x) =
                       tb(hecke_alpha_one_bar k M m x)) /\
              (!x. x IN ring_carrier(x1_function_field_bar k h M)
                   ==> hecke_beta_one_bar k M m (diamond_aut_bar k h M d x) =
                       tb(hecke_beta_one_bar k M m x))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[x1_function_field_bar; diamond_aut_bar; x1x0_function_field_c;
    hecke_alpha_one_bar; hecke_beta_one_bar; hecke_beta_one_bar_of;
    hecke_beta_one_bar_ring_hom_of; x1_function_field; x1_function_field_c] THEN
  ASM_CASES_TAC `coprime(d:num,M)` THENL
   [ALL_TAC;
    EXISTS_TAC `I:(((1->num)->B)#((1->num)->B)->bool)->
                  (((1->num)->B)#((1->num)->B)->bool)` THEN
    ASM_SIMP_TAC[DIAMOND_AUT_OF_NOT_COPRIME; BASE_CHANGE_AUT_I; I_THM] THEN
    REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM; PERMUTES_I; RING_AUTOMORPHISM_I;
                I_THM]] THEN
  MP_TAC(ISPECL [`M:num`; `m:num`; `d:num`] GAMMA0_MUL_EXISTS_MAT2_A_CONG) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `gm:mat2` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(M:num) divides M * m /\ ~((M:num) * m = 0)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [MESON_TAC[DIVIDES_RMUL; DIVIDES_REFL];
                    ASM_REWRITE_TAC[MULT_EQ_0]]; ALL_TAC] THEN
  MP_TAC(ISPECL
         [`congruence_subgroup_1 M INTER
          congruence_subgroup_0 (M * m)`; `gm:mat2`]
    QEXP_FUNCTION_FIELD_C_SLASH_AUTOMORPHISM) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[IN_INTER; CONGRUENCE_SUBGROUP_1_TRANSLATION;
                  CONGRUENCE_SUBGROUP_0_TRANSLATION];
      ASM_MESON_TAC[GAMMA0_IN_SL2Z];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC GAMMA1_INTER_GAMMA0_SLASH_GAMMA0 THEN
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC GAMMA1_INTER_GAMMA0_SLASH_GAMMA0 THEN
      ASM_SIMP_TAC[GAMMA0_ADJ];
      REPEAT STRIP_TAC THEN
      MATCH_MP_TAC GAMMA1_INTER_GAMMA0_SLASH_RATIO_RATIONAL THEN
      MAP_EVERY EXISTS_TAC [`pf:(1->num)->int`; `pg:(1->num)->int`] THEN
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN
      MATCH_MP_TAC GAMMA1_INTER_GAMMA0_SLASH_RATIO_RATIONAL THEN
      MAP_EVERY EXISTS_TAC [`pf:(1->num)->int`; `pg:(1->num)->int`] THEN
      ASM_SIMP_TAC[GAMMA0_ADJ]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `sg:(((1->num)->real)#((1->num)->real)->bool)->
        (((1->num)->real)#((1->num)->real)->bool)` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`M:num`; `(M:num) * m`; `d:num`; `gm:mat2`;
    `sg:(((1->num)->real)#((1->num)->real)->bool)->
        (((1->num)->real)#((1->num)->real)->bool)`]
    SLASH_AUT_EQ_DIAMOND_AUT_X1) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o
    REWRITE_RULE[x1_function_field; x1_function_field_c]) THEN
  MP_TAC(ISPECL [`M:num`; `m:num`; `d:num`; `gm:mat2`;
    `sg:(((1->num)->real)#((1->num)->real)->bool)->
        (((1->num)->real)#((1->num)->real)->bool)`]
    SLASH_AUT_QEXPAND_DIAMOND_AUT_X1) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o
    REWRITE_RULE[x1_function_field; x1_function_field_c]) THEN
  ASSUME_TAC(REWRITE_RULE[x1_function_field; x1_function_field_c]
    (SPECL [`M:num`; `d:num`] DIAMOND_AUT_IN_X1_FUNCTION_FIELD)) THEN
  MP_TAC(ISPECL
         [`k:B ring`; `h:real->B`; `congruence_subgroup_1 M`; `diamond_aut M
          d`]
    BASE_CHANGE_AUT_QEXP_FUNCTION_FIELD_C) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`M:num`; `d:num`] DIAMOND_AUT_IN_GALOIS_GROUP) THEN
    REWRITE_TAC[x1_function_field; x1_function_field_c];
    STRIP_TAC] THEN
  MP_TAC(ISPECL
         [`k:B ring`; `h:real->B`; `congruence_subgroup_1 M INTER
          congruence_subgroup_0 (M * m)`;
    `sg:(((1->num)->real)#((1->num)->real)->bool)->
        (((1->num)->real)#((1->num)->real)->bool)`]
    QEXP_FUNCTION_FIELD_C_BASE_CHANGE_AUT_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `tb:(((1->num)->B)#((1->num)->B)->bool)->
                  (((1->num)->B)#((1->num)->B)->bool)` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `tb:(((1->num)->B)#((1->num)->B)->bool)->
                 (((1->num)->B)#((1->num)->B)->bool)` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier(laurent_base_change (rational_field,k) (h:real->B)
                 (qexp_function_field_c rational_field
                  (congruence_subgroup_1 M)))
        ==> base_change_aut k h
            (qexp_function_field_c rational_field (congruence_subgroup_1
            M))
              (diamond_aut M d) x =
            (tb:(((1->num)->B)#((1->num)->B)->bool)->
                (((1->num)->B)#((1->num)->B)->bool)) x`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `congruence_subgroup_1 M`;
      `congruence_subgroup_1 M INTER
          congruence_subgroup_0 (M * m)`; `diamond_aut M d`;
      `sg:(((1->num)->real)#((1->num)->real)->bool)->
          (((1->num)->real)#((1->num)->real)->bool)`;
      `base_change_aut k (h:real->B)
         (qexp_function_field_c rational_field (congruence_subgroup_1 M))
             (diamond_aut M d)`;
      `tb:(((1->num)->B)#((1->num)->B)->bool)->
          (((1->num)->B)#((1->num)->B)->bool)`]
      BASE_CHANGE_AUT_EQ_ON_SUBFIELD) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[INTER_SUBSET]; SIMP_TAC[]];
    ASM_REWRITE_TAC[]] THEN
  X_GEN_TAC `x:((1->num)->B)#((1->num)->B)->bool` THEN DISCH_TAC THEN
  COND_CASES_TAC THENL [REWRITE_TAC[]; ASM_SIMP_TAC[]] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[hecke_beta_one_defined; x1_function_field;
    x1_function_field_c; x1x0_function_field_c]) THEN
  SUBGOAL_THEN
   `!G. ring_carrier(qexp_function_field_c rational_field G) SUBSET
        ring_carrier(laurent_field rational_field)` ASSUME_TAC THENL
   [REWRITE_TAC[QEXP_FUNCTION_FIELD_C; RING_CARRIER_SUBFIELD_GENERATED_SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`;
    `qexp_function_field_c rational_field (congruence_subgroup_1 M)`;
    `qexp_function_field_c rational_field
        (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * m))`;
    `m:num`; `diamond_aut M d`;
    `sg:(((1->num)->real)#((1->num)->real)->bool)->
        (((1->num)->real)#((1->num)->real)->bool)`;
    `base_change_aut k (h:real->B)
       (qexp_function_field_c rational_field (congruence_subgroup_1 M))
           (diamond_aut M d)`;
    `tb:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->B)#((1->num)->B)->bool)`]
    BASE_CHANGE_AUT_QEXPAND_INTERTWINE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN MATCH_MP_TAC] THEN
  ASM_REWRITE_TAC[]);;

the_interface := jonediamondaut_saved_interface;;
