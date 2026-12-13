(* ========================================================================= *)
(* Diamond-type automorphisms of the q-expansion function field of           *)
(* Gamma_H(M) over a field of characteristic zero. For a field k with        *)
(* ring_char k = 0, M <> 0 and a subgroup H of the units mod M               *)
(* (zmod_unit_subgroup M H, mf_gammah.ml), there is a map rho on 2x2 integer *)
(* matrices such that, for g in Gamma_0(M), rho g is a k-automorphism of     *)
(* qexp_function_field_c k (gammaH M H) (an element of its Galois group over *)
(* laurent_const k); rho (g h) = rho g o rho h on the field (the monoid law, *)
(* stated pointwise); rho g is the identity for g in gammaH M H and for -I,  *)
(* and fixes the subfield qexp_function_field_c k (congruence_subgroup_0 M); *)
(* and rho g maps the ratio of integral q-expansions pf / pg of gammaH-forms *)
(* f, f' of weight w to pf1 / pg1 whenever f1 = c (f |[w] g) and g1 = c (f'  *)
(* |[w] g) on the upper half plane (c <> 0).                                 *)
(*                                                                           *)
(* Route: the slash automorphisms over Q of jonediamondaut.ml for G =        *)
(* gammaH M H (QEXP_FUNCTION_FIELD_C_SLASH_AUTOMORPHISM), unique on the      *)
(* ratios of integral q-expansions, composed through the a-entry congruence  *)
(* of Gamma_1 forms, then base changed to k (base_change_aut, jonehecke.ml)  *)
(* along a ring homomorphism Q -> k. Weights are numbers, as in              *)
(* mf_levelaut.ml.                                                           *)
(*                                                                           *)
(* General lemmas first: q-expansion integrality and int_series_c algebra    *)
(* (the IS_INTEGRAL_QEXP and INT_SERIES_C lemmas),                           *)
(* LAURENT_EMBED_QCOEFF_RATIO_CMUL, INT_SERIES_C_RATIONAL_EQ_0_QCOEFF,       *)
(* GAMMAH_SLASH_INTEGRAL_QEXP_CMUL, GAMMAH_SLASH_GAMMA0_RATIO_RATIONAL,      *)
(* QEXP_FUNCTION_FIELD_C_AUT_EQ_ON_INT_RATIOS.                               *)
(*                                                                           *)
(* Main statement:                                                           *)
(*   EXISTS_MONOID_HOM_GAMMA0_ALG_EQUIV_QEXP_FUNCTION_FIELD_C_GAMMAH_OF_     *)
(*     CHAR_ZERO                                                             *)
(* ========================================================================= *)
(* Pruned for this repository: 14 of the 15 theorems of this file are kept.  *)

type_invention_error := false;;

let mf_dazlevel_saved_interface = !the_interface;;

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
needs "ANT/algmisc.ml";;
needs "ANT/integral.ml";;
needs "ANT/ideal_arith.ml";;
needs "ANT/dedekind.ml";;
needs "ANT/dedekind_struct.ml";;
needs "ANT/dedekind_local.ml";;
needs "ANT/dedekind_valuation.ml";;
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
needs "Library/modules.ml";;
needs "Library/vectorspaces.ml";;
needs "ANT/valuation_ring.ml";;
needs "Library/pidmodules.ml";;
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
needs "Multivariate/complex_ring.ml";;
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
needs "FLT/mf_structure.ml";;
needs "FLT/mf_arith.ml";;
prioritize_complex();;
needs "FLT/modcurve_x1.ml";;
needs "FLT/mf_gammah.ml";;
needs "FLT/modcurve_gamma0unitsfaith.ml";;
type_invention_error := false;;
needs "100/sqrt.ml";;
needs "Multivariate/lpspaces.ml";;
needs "100/fourier.ml";;
needs "Library/sl2z.ml";;
needs "Algebra/hopf.ml";;
prioritize_real();;
needs "FLT/finflat.ml";;
needs "FLT/integralextend.ml";;
prioritize_complex();;
needs "FLT/jonediamondaut.ml";;
needs "FLT/mf_g0ptrace.ml";;
needs "FLT/hopfpointcount.ml";;
needs "FLT/mf_frickesum.ml";;
type_invention_error := false;;
needs "FLT/modcurve_basechangegal.ml";;

type_invention_error := true;;

prioritize_complex();;

let POWSER_RING_INTEGER_RING_CARRIER = prove
 (`!p:(1->num)->int. p IN ring_carrier(powser_ring integer_ring (:1))`,
  REWRITE_TAC[LRW_POWSER1_CARRIER; INTEGER_RING; IN_UNIV]);;

let INT_SERIES_C_ADD = prove
 (`!(k:A ring) (p:(1->num)->int) q.
        field k
        ==> int_series_c k (ring_add (powser_ring integer_ring (:1)) p q) =
            ring_add (laurent_field k) (int_series_c k p) (int_series_c k q)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_INT_SERIES_C) THEN
  DISCH_THEN(fun th -> SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th;
                                 POWSER_RING_INTEGER_RING_CARRIER]));;

let INT_SERIES_C_MUL = prove
 (`!(k:A ring) (p:(1->num)->int) q.
        field k
        ==> int_series_c k (ring_mul (powser_ring integer_ring (:1)) p q) =
            ring_mul (laurent_field k) (int_series_c k p) (int_series_c k q)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_INT_SERIES_C) THEN
  DISCH_THEN(fun th -> SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
                                 POWSER_RING_INTEGER_RING_CARRIER]));;

let IS_INTEGRAL_QEXP_ADD = prove
 (`!f g (p:(1->num)->int) (q:(1->num)->int).
        qexp1 f /\ qexp1 g /\ is_integral_qexp f p /\ is_integral_qexp g q
        ==> is_integral_qexp (\z. f z + g z)
              (ring_add (powser_ring integer_ring (:1)) p q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:complex->complex`; `g:complex->complex`] QEXP1_ADD) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[IS_INTEGRAL_QEXP] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IS_INTEGRAL_QEXP]) THEN GEN_TAC THEN
  ASM_REWRITE_TAC[POWSER_RING_CLAUSES; poly_add; INTEGER_RING;
                  int_add_th; CX_ADD]);;

let IS_INTEGRAL_QEXP_MUL = prove
 (`!f g (p:(1->num)->int) (q:(1->num)->int).
        qexp1 f /\ qexp1 g /\ is_integral_qexp f p /\ is_integral_qexp g q
        ==> is_integral_qexp (\z. f z * g z)
              (ring_mul (powser_ring integer_ring (:1)) p q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:complex->complex`; `g:complex->complex`] QEXP1_MUL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[IS_INTEGRAL_QEXP] THEN
  SUBGOAL_THEN
   `!n. real_of_int (coeff n (ring_mul (powser_ring integer_ring (:1))
                      (p:(1->num)->int) q)) =
        sum(0..n) (\i. real_of_int (coeff i p) *
                       real_of_int (coeff (n - i) q))`
  MP_TAC THENL
   [REWRITE_TAC[POWSER_RING_CLAUSES; COEFF_POLY_MUL; INTEGER_RING_SUM;
                INTEGER_RING; int_isum; int_mul_th];
    REWRITE_TAC[COEFF] THEN DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IS_INTEGRAL_QEXP]) THEN
  ASM_REWRITE_TAC[GSYM CX_MUL; VSUM_CX]);;

let IS_INTEGRAL_QEXP_INT_CMUL = prove
 (`!f (p:(1->num)->int) n.
        qexp1 f /\ is_integral_qexp f p
        ==> is_integral_qexp (\z. Cx(real_of_int n) * f z) (\m. n * p m)`,
  SIMP_TAC[IS_INTEGRAL_QEXP; QCOEFF_CMUL_QEXP1; int_mul_th; CX_MUL]);;

let IS_INTEGRAL_QEXP_EQ_ZERO = prove
 (`!f. qexp1 f /\ is_integral_qexp f (ring_0 (powser_ring integer_ring (:1)))
       ==> !z. z IN upper_halfplane ==> f z = Cx(&0)`,
  REWRITE_TAC[qexp1; IS_INTEGRAL_QEXP; POWSER_RING_CLAUSES; INTEGER_RING;
              poly_0; poly_const; COND_ID; int_of_num_th] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_LZERO] THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
  MESON_TAC[SERIES_0; SERIES_UNIQUE]);;

let INT_SERIES_C_INT_CMUL = prove
 (`!(k:A ring) n (p:(1->num)->int).
        field k
        ==> int_series_c k (\m. n * p m) =
            ring_mul (laurent_field k) (ring_of_int (laurent_field k) n)
                     (int_series_c k p)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\m. n * (p:(1->num)->int) m) =
    ring_mul (powser_ring integer_ring (:1))
             (ring_of_int (powser_ring integer_ring (:1)) n) p`
  SUBST1_TAC THENL
   [MP_TAC(SPEC `n:int` (MATCH_MP RING_HOMOMORPHISM_RING_OF_INT
      (ISPECL [`integer_ring`; `(:1)`] RING_HOMOMORPHISM_POWSER_CONST))) THEN
    REWRITE_TAC[INTEGER_RING_OF_INT; I_THM] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(SPEC `p:(1->num)->int` POWSER_RING_INTEGER_RING_CARRIER) THEN
    REWRITE_TAC[POWSER_RING; IN_ELIM_THM] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[POWSER_MUL_CONST; INTEGER_RING; IN_UNIV];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_INT_SERIES_C) THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th)]) THEN
  FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
  REWRITE_TAC[POWSER_RING_INTEGER_RING_CARRIER; RING_OF_INT]);;

let LAURENT_EMBED_QCOEFF_RATIO_CMUL = prove
 (`!c (u:complex->complex) (v:complex->complex).
        ~(c = Cx(&0)) /\ qexp1 u /\ qexp1 v /\
        ~(!n. qcoefficient (&1) v n = Cx(&0))
        ==> ring_div (laurent_field complex_ring)
             (laurent_embed complex_ring
               (\m:1->num. qcoefficient (&1) (\z. c * u z) (m one)))
             (laurent_embed complex_ring
               (\m:1->num. qcoefficient (&1) (\z. c * v z) (m one))) =
            ring_div (laurent_field complex_ring)
             (laurent_embed complex_ring
              (\m:1->num. qcoefficient (&1) u (m one)))
             (laurent_embed complex_ring
              (\m:1->num. qcoefficient (&1) v (m one)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(laurent_field complex_ring)` ASSUME_TAC THENL
   [MESON_TAC[LAURENT_FIELD; FIELD_COMPLEX_RING]; ALL_TAC] THEN
  SUBGOAL_THEN
   `qexp1 (\z. c * (u:complex->complex) z) /\
    qexp1 (\z. c * (v:complex->complex) z) /\
    ~(!n. qcoefficient (&1) (\z. c * (v:complex->complex) z) n = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[QEXP1_CMUL; COMPLEX_ENTIRE]; ALL_TAC] THEN
  ASM_SIMP_TAC[FIELD_DIV_EQ_CROSS; LAURENT_EMBED_QCOEFF_IN;
               LAURENT_EMBED_QCOEFF_EQ_0] THEN
  ASM_SIMP_TAC[GSYM QEXP1_LAURENT_SERIES_MUL] THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `m:1->num` THEN
  AP_THM_TAC THEN MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING);;

let INT_SERIES_C_RATIONAL_EQ_0_QCOEFF = prove
 (`!(f:complex->complex) p.
        is_integral_qexp f p
        ==> (int_series_c rational_field p =
             ring_0 (laurent_field rational_field) <=>
             !n. qcoefficient (&1) f n = Cx(&0))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(rational_field,complex_ring) Cx`
  ASSUME_TAC THENL
   [REWRITE_TAC[ring_homomorphism; RATIONAL_FIELD_CLAUSES;
                COMPLEX_RING_CLAUSES; SUBSET; IN_UNIV;
                CX_NEG; CX_ADD; CX_MUL];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM LAURENT_EMBED_QCOEFF_EQ_0] THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o
    MATCH_MP INT_SERIES_C_COMPLEX_OF_INTEGRAL_QEXP) THEN
  MP_TAC(ISPECL [`rational_field`; `complex_ring`; `Cx`; `p:(1->num)->int`]
    LAURENT_COEFFMAP_INT_SERIES_C) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; FIELD_COMPLEX_RING] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`rational_field`; `complex_ring`; `Cx`]
    LAURENT_COEFFMAP_INJECTIVE) THEN
  MP_TAC(ISPECL [`rational_field`; `complex_ring`; `Cx`]
    RING_HOMOMORPHISM_LAURENT_COEFFMAP) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; FIELD_COMPLEX_RING] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
  DISCH_THEN(MP_TAC o SPECL [`int_series_c rational_field p`;
                             `ring_0 (laurent_field rational_field)`]) THEN
  ASM_SIMP_TAC[RING_0; INT_SERIES_C_IN_CARRIER; FIELD_RATIONAL_FIELD] THEN
  ASM_MESON_TAC[]);;

let GAMMAH_SLASH_INTEGRAL_QEXP_CMUL = prove
 (`!N H k (f:complex->complex) p A.
     ~(N = 0) /\ zmod_unit_subgroup N H /\
     modular_form k (gammaH N H) f /\ is_integral_qexp f p /\
         A IN congruence_subgroup_0 N
     ==> ?D f1 p1. ~(D = &0) /\ modular_form k (gammaH N H) f1 /\
                   is_integral_qexp f1 p1 /\
                   (!z. z IN upper_halfplane
                     ==> f1 z = Cx(real_of_int D) * modular_slash (&k) A f z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`N:num`; `k:num`; `f:complex->complex`; `p:(1->num)->int`;
                 `A:mat2`] GAMMA0_SLASH_INTEGRAL_QEXP_CMUL) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[MODULAR_FORM_GAMMAH_IMP_GAMMA1]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `D:int` (X_CHOOSE_THEN `g1:complex->complex`
    (X_CHOOSE_THEN `p1:(1->num)->int` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC
   [`D:int`; `\z. Cx(real_of_int D) *
    modular_slash (&k) A (f:complex->complex) z`;
    `p1:(1->num)->int`] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    MATCH_MP_TAC MODULAR_FORM_CMUL THEN REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC MODULAR_FORM_GAMMAH_SLASH_GAMMA0 THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[IS_INTEGRAL_QEXP] THEN
    SUBGOAL_THEN
     `qcoefficient (&1)
         (\z. Cx(real_of_int D) * modular_slash (&k) A (f:complex->complex) z)
             =
      qcoefficient (&1) g1` SUBST1_TAC THENL
     [MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN ASM_SIMP_TAC[];
      RULE_ASSUM_TAC(REWRITE_RULE[IS_INTEGRAL_QEXP]) THEN ASM_REWRITE_TAC[]];
    REWRITE_TAC[]]);;

let GAMMAH_SLASH_GAMMA0_RATIO_RATIONAL =
  (* local copy of RING_HOMOMORPHISM_RATIONAL_COMPLEX_CX, *)
  (* FLT/modcurve_unitseries.ml *)
  let cxhom = prove
   (`ring_homomorphism(rational_field,complex_ring) Cx`,
    REWRITE_TAC[ring_homomorphism; RATIONAL_FIELD_CLAUSES;
                COMPLEX_RING_CLAUSES; SUBSET; IN_UNIV;
                CX_NEG; CX_ADD; CX_MUL]) in
  prove
 (`!M H A w (f:complex->complex) (g:complex->complex) pf pg.
     ~(M = 0) /\ zmod_unit_subgroup M H /\ A IN congruence_subgroup_0 M /\
     modular_form w (gammaH M H) f /\ modular_form w (gammaH M H) g /\
     is_integral_qexp f pf /\ is_integral_qexp g pg /\
     ~(int_series_c rational_field pg = ring_0 (laurent_field rational_field))
     ==> ?y. y IN ring_carrier(qexp_function_field_c rational_field
                               (gammaH M H)) /\
             laurent_coeffmap (rational_field,complex_ring) Cx y =
             ring_div (laurent_field complex_ring)
              (laurent_embed complex_ring
                (\m:1->num. qcoefficient (&1) (modular_slash (&w) A f)
                 (m one)))
              (laurent_embed complex_ring
                (\m:1->num. qcoefficient (&1) (modular_slash (&w) A g)
                 (m one)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!n. (ring_mat2 (&1) n (&0) (&1):mat2) IN
      gammaH M H` ASSUME_TAC THENL
   [ASM_SMT_TAC[MAT2_TPOW_IN_GAMMAH; zmod_unit_subgroup]; ALL_TAC] THEN
  MP_TAC(ISPECL [`M:num`; `H:num->bool`; `w:num`;
                 `f:complex->complex`; `pf:(1->num)->int`;
                 `A:mat2`] GAMMAH_SLASH_INTEGRAL_QEXP_CMUL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `D:int` (X_CHOOSE_THEN `f1:complex->complex`
    (X_CHOOSE_THEN `p1:(1->num)->int` STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`M:num`; `H:num->bool`; `w:num`;
                 `g:complex->complex`; `pg:(1->num)->int`;
                 `A:mat2`] GAMMAH_SLASH_INTEGRAL_QEXP_CMUL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `D':int` (X_CHOOSE_THEN `g1:complex->complex`
    (X_CHOOSE_THEN `q1:(1->num)->int` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `!k (h:complex->complex). modular_form k (gammaH M H) h
                ==> qexp1 h` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC QEXP1_MODULAR_FORM_TPOW THEN
    MAP_EVERY EXISTS_TAC [`k:num`; `gammaH M H`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `modular_form w (gammaH M H)
      (modular_slash (&w) A (f:complex->complex)) /\
                modular_form w (gammaH M H)
                    (modular_slash (&w) A (g:complex->complex))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC MODULAR_FORM_GAMMAH_SLASH_GAMMA0 THEN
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
   [MATCH_MP_TAC FORM_SLASH_QCOEFF_NONZERO THEN EXISTS_TAC `gammaH M H` THEN
    ASM_SIMP_TAC[] THEN ASM_SMT_TAC[GAMMA0_IN_SL2Z];
    ALL_TAC] THEN
  ABBREV_TAC `Fq = \z. Cx(real_of_int D') * (f1:complex->complex) z` THEN
  ABBREV_TAC `Gq = \z. Cx(real_of_int D) * (g1:complex->complex) z` THEN
  SUBGOAL_THEN
   `modular_form w (gammaH M H) Fq /\ modular_form w (gammaH M H) Gq /\
    is_integral_qexp Fq (\m:1->num. (D':int) * (p1:(1->num)->int) m) /\
        is_integral_qexp Gq (\m:1->num. (D:int) * (q1:(1->num)->int) m) /\
    !z. z IN upper_halfplane
        ==> Fq z * modular_slash (&w) A (g:complex->complex) z =
            modular_slash (&w) A (f:complex->complex) z * Gq z`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["Fq"; "Gq"] THEN
    SIMP_TAC[MODULAR_FORM_CMUL;
      ASSUME `modular_form w (gammaH M H) (f1:complex->complex)`;
      ASSUME `modular_form w (gammaH M H) (g1:complex->complex)`] THEN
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
   [MP_TAC(ISPECL [`rational_field`; `gammaH M H`]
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

let QEXP_FUNCTION_FIELD_C_AUT_EQ_ON_INT_RATIOS = prove
 (`!G (s:(((1->num)->real)#((1->num)->real)->bool)->
         (((1->num)->real)#((1->num)->real)->bool)) s'.
     s IN group_carrier(galois_group(rational_field,
            qexp_function_field_c rational_field G)
            (laurent_const rational_field)) /\
     s' IN group_carrier(galois_group(rational_field,
            qexp_function_field_c rational_field G)
            (laurent_const rational_field)) /\
     (!w f g pf pg.
        modular_form w G f /\ modular_form w G g /\
        is_integral_qexp f pf /\ is_integral_qexp g pg /\
        ~(int_series_c rational_field pg =
          ring_0 (laurent_field rational_field))
        ==> s (ring_div (laurent_field rational_field)
                (int_series_c rational_field pf)
                (int_series_c rational_field pg)) =
            s' (ring_div (laurent_field rational_field)
                (int_series_c rational_field pf)
                (int_series_c rational_field pg)))
     ==> s = s'`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`laurent_const rational_field`;
    `s:(((1->num)->real)#((1->num)->real)->bool)->
       ((1->num)->real)#((1->num)->real)->bool`;
    `s':(((1->num)->real)#((1->num)->real)->bool)->
        ((1->num)->real)#((1->num)->real)->bool`;
    `rational_field`; `qexp_function_field_c rational_field G`;
    `int_form_ratios_c rational_field G`]
   GALOIS_GROUP_EQ_ON_GENERATORS) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
    MESON_TAC[FIELD_SUBFIELD_GENERATED; LAURENT_FIELD; FIELD_RATIONAL_FIELD];
    REWRITE_TAC[QEXP_FUNCTION_FIELD_C; SUBFIELD_GENERATED_IDEMPOT];
    REWRITE_TAC[INT_FORM_RATIOS_C; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[]]);;

let EXISTS_MONOID_HOM_GAMMA0_ALG_EQUIV_QEXP_FUNCTION_FIELD_C_GAMMAH_OF_CHAR_ZERO
  =
  prove
 (`!(k:B ring) M (H:num->bool).
     field k /\ ring_char k = 0 /\ ~(M = 0) /\ zmod_unit_subgroup M H
     ==> ?rho. (!g. g IN congruence_subgroup_0 M
                    ==> rho g IN group_carrier
                          (galois_group(k,qexp_function_field_c k (gammaH M H))
                                       (laurent_const k))) /\
               (!g h x. g IN congruence_subgroup_0 M /\
                h IN congruence_subgroup_0 M /\
                        x IN ring_carrier(qexp_function_field_c k (gammaH M H))
                        ==> rho (ring_matrix_mul integer_ring g h) x =
                            rho g (rho h x)) /\
               (!g x. g IN gammaH M H /\
                      x IN ring_carrier(qexp_function_field_c k (gammaH M H))
                      ==> rho g x = x) /\
               (!x. x IN ring_carrier(qexp_function_field_c k (gammaH M H))
                    ==> rho (mat2_neg (ring_matrix_1 integer_ring)) x = x) /\
               (!g x. g IN congruence_subgroup_0 M /\
                      x IN
                          ring_carrier(qexp_function_field_c k (gammaH M H)) /\
                      x IN
                          ring_carrier(qexp_function_field_c k
                                       (congruence_subgroup_0 M))
                      ==> rho g x = x) /\
               (!g w f f' f1 g1 (pf:(1->num)->int) (pg:(1->num)->int)
                  (pf1:(1->num)->int) (pg1:(1->num)->int) c.
                  g IN congruence_subgroup_0 M /\ ~(c = Cx(&0)) /\
                  modular_form w (gammaH M H) f /\
                  modular_form w (gammaH M H) f' /\
                  modular_form w (gammaH M H) f1 /\
                  modular_form w (gammaH M H) g1 /\
                  is_integral_qexp f pf /\ is_integral_qexp f' pg /\
                  is_integral_qexp f1 pf1 /\ is_integral_qexp g1 pg1 /\
                  (!z. z IN upper_halfplane
                   ==> f1 z = c * modular_slash (&w) g f z) /\
                  (!z. z IN upper_halfplane
                   ==> g1 z = c * modular_slash (&w) g f' z) /\
                  ~(int_series_c k pg = ring_0 (laurent_field k)) /\
                  ~(int_series_c k pg1 = ring_0 (laurent_field k))
                  ==> rho g (ring_div (laurent_field k) (int_series_c k pf)
                                      (int_series_c k pg)) =
                      ring_div (laurent_field k) (int_series_c k pf1)
                               (int_series_c k pg1))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(rational_field,complex_ring) Cx`
  ASSUME_TAC THENL
   [REWRITE_TAC[ring_homomorphism; RATIONAL_FIELD_CLAUSES;
                COMPLEX_RING_CLAUSES; SUBSET; IN_UNIV;
                CX_NEG; CX_ADD; CX_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. (ring_mat2 (&1) n (&0) (&1):mat2) IN
      gammaH M H` ASSUME_TAC THENL
   [ASM_MESON_TAC[MAT2_TPOW_IN_GAMMAH; zmod_unit_subgroup]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!w (u:complex->complex). modular_form w (gammaH M H) u ==> qexp1 u`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC QEXP1_MODULAR_FORM_TPOW THEN
    MAP_EVERY EXISTS_TAC [`w:num`; `gammaH M H`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w (u:complex->complex).
      modular_form w (congruence_subgroup_0 M) u
          ==> modular_form w (gammaH M H) u`
  ASSUME_TAC THENL
   [REWRITE_TAC[MODULAR_FORM_ALT; modular_form_mult] THEN
    MESON_TAC[SUBSET; GAMMAH_SUBSET_GAMMA0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field(laurent_field complex_ring) /\
    field(laurent_field rational_field) /\
    field(laurent_field (k:B ring))` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[LAURENT_FIELD; FIELD_COMPLEX_RING; FIELD_RATIONAL_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(qexp_function_field_c rational_field (gammaH M H)) SUBSET
    ring_carrier(laurent_field rational_field)` ASSUME_TAC THENL
   [REWRITE_TAC[QEXP_FUNCTION_FIELD_C;
                RING_CARRIER_SUBFIELD_GENERATED_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w (fa:complex->complex) (fb:complex->complex) pa pb.
     modular_form w (gammaH M H) fa /\ modular_form w (gammaH M H) fb /\
 is_integral_qexp fa pa /\ is_integral_qexp fb pb /\
 ~(int_series_c rational_field pb = ring_0 (laurent_field rational_field))
     ==> ring_div (laurent_field rational_field)
 (int_series_c rational_field pa)
 (int_series_c rational_field pb) IN ring_carrier(qexp_function_field_c
   rational_field (gammaH M H))`
  (LABEL_TAC "rin") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`rational_field`; `gammaH M H`]
      QEXP_FUNCTION_FIELD_C_INT_FORM_RATIOS) THEN
    REWRITE_TAC[FIELD_RATIONAL_FIELD; SUBSET; INT_FORM_RATIOS_C] THEN
    DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC [`w:num`; `fa:complex->complex`;
      `fb:complex->complex`; `pa:(1->num)->int`; `pb:(1->num)->int`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* S2: a slash automorphism over Q for each matrix of Gamma_0(M) *)
  SUBGOAL_THEN
   `!gm. gm IN congruence_subgroup_0 M
         ==> ?s:(((1->num)->real)#((1->num)->real)->bool)->(((1->num)->
           real)#((1->num)->real)->bool). s IN group_carrier
 (galois_group(rational_field,qexp_function_field_c rational_field
               (gammaH M H))
  (laurent_const rational_field)) /\ (!w (fa:complex->complex) (fb:complex->
    complex) pa pb.
 modular_form w (gammaH M H) fa /\ modular_form w (gammaH M H) fb /\
 is_integral_qexp fa pa /\ is_integral_qexp fb pb /\
 ~(int_series_c rational_field pb = ring_0 (laurent_field rational_field))
 ==> laurent_coeffmap (rational_field,complex_ring) Cx
 (s (ring_div (laurent_field rational_field)
 (int_series_c rational_field pa)
 (int_series_c rational_field pb))) =
 ring_div (laurent_field complex_ring)
 (laurent_embed complex_ring
 (\m:1->num. qcoefficient (&1) (modular_slash (&w) gm fa) (m one)))
 (laurent_embed complex_ring
 (\m:1->num. qcoefficient (&1) (modular_slash (&w) gm fb) (m one))))`
  MP_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_SLASH_AUTOMORPHISM THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      ASM_MESON_TAC[GAMMA0_IN_SL2Z];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULAR_FORM_GAMMAH_SLASH_GAMMA0 THEN
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULAR_FORM_GAMMAH_SLASH_GAMMA0 THEN
      ASM_SIMP_TAC[GAMMA0_ADJ];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC GAMMAH_SLASH_GAMMA0_RATIO_RATIONAL THEN
      ASM_SMT_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC GAMMAH_SLASH_GAMMA0_RATIO_RATIONAL THEN
      ASM_SMT_TAC[GAMMA0_ADJ]];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `sg:mat2->(((1->num)->real)#((1->num)->real)->
    bool)->(((1->num)->real)#((1->num)->real)->bool)` (LABEL_TAC "sg")) THEN
  MP_TAC(ISPEC `k:B ring` RATIONAL_FIELD_HOMOMORPHISM_CHAR_0_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `h0:real->B` STRIP_ASSUME_TAC) THEN
  (* the ratio formula over Q *)
  SUBGOAL_THEN
   `!gm w (f:complex->complex) (f':complex->complex)
      (f1:complex->complex) (g1:complex->complex) pf pg pf1 pg1 c.
      gm IN congruence_subgroup_0 M /\ ~(c = Cx(&0)) /\
      modular_form w (gammaH M H) f /\ modular_form w (gammaH M H) f' /\
 is_integral_qexp f pf /\ is_integral_qexp f' pg /\
 ~(int_series_c rational_field pg = ring_0 (laurent_field rational_field)) /\
      modular_form w (gammaH M H) f1 /\ modular_form w (gammaH M H) g1 /\
 is_integral_qexp f1 pf1 /\ is_integral_qexp g1 pg1 /\
 ~(int_series_c rational_field pg1 = ring_0 (laurent_field rational_field)) /\
      (!z. z IN upper_halfplane ==> f1 z = c * modular_slash (&w) gm f z) /\
      (!z. z IN upper_halfplane ==> g1 z = c * modular_slash (&w) gm f' z)
      ==> sg gm (ring_div (laurent_field rational_field)
 (int_series_c rational_field pf)
 (int_series_c rational_field pg)) =
          ring_div (laurent_field rational_field)
 (int_series_c rational_field pf1)
 (int_series_c rational_field pg1)`
  (LABEL_TAC "c6q") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "sg" (MP_TAC o SPEC `gm:mat2`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPECL
      [`w:num`; `f:complex->complex`; `f':complex->complex`;
       `pf:(1->num)->int`; `pg:(1->num)->int`])) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    SUBGOAL_THEN `gm IN group_carrier modular_group` ASSUME_TAC THENL
     [ASM_SMT_TAC[GAMMA0_IN_SL2Z]; ALL_TAC] THEN
    SUBGOAL_THEN
     `modular_form w (gammaH M H) (modular_slash (&w) gm (f:complex->complex))
         /\
      modular_form w (gammaH M H)
          (modular_slash (&w) gm (f':complex->complex))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC MODULAR_FORM_GAMMAH_SLASH_GAMMA0 THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`rational_field`; `complex_ring`; `Cx`]
      LAURENT_COEFFMAP_INJECTIVE) THEN
    ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; FIELD_COMPLEX_RING] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "rin" (MP_TAC o SPECL [`w:num`; `f:complex->complex`;
        `f':complex->complex`; `pf:(1->num)->int`; `pg:(1->num)->int`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[IN_GALOIS_GROUP]) THEN
      ASM_SMT_TAC[SUBSET; PERMUTES_IN_IMAGE];
      USE_THEN "rin" (MP_TAC o SPECL [`w:num`; `f1:complex->complex`;
        `g1:complex->complex`; `pf1:(1->num)->int`; `pg1:(1->num)->int`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_SMT_TAC[SUBSET]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`f:complex->complex`; `f':complex->complex`;
                   `pf:(1->num)->int`; `pg:(1->num)->int`]
      LAURENT_COEFFMAP_CX_INTEGRAL_RATIO) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL [`f1:complex->complex`; `g1:complex->complex`;
                   `pf1:(1->num)->int`; `pg1:(1->num)->int`]
      LAURENT_COEFFMAP_CX_INTEGRAL_RATIO) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    SUBGOAL_THEN
     `~(!n. qcoefficient (&1) (modular_slash (&w) gm (f':complex->complex)) n =
        Cx(&0))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC FORM_SLASH_QCOEFF_NONZERO THEN
      EXISTS_TAC `gammaH M H` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `qexp1 (f1:complex->complex) /\ qexp1 (g1:complex->complex) /\
      qexp1 (modular_slash (&w) gm (f:complex->complex)) /\
      qexp1 (modular_slash (&w) gm (f':complex->complex))` STRIP_ASSUME_TAC
      THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
      EXISTS_TAC `w:num` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[FIELD_DIV_EQ_CROSS; LAURENT_EMBED_QCOEFF_IN;
                 LAURENT_EMBED_QCOEFF_EQ_0] THEN
    ASM_SIMP_TAC[GSYM QEXP1_LAURENT_SERIES_MUL] THEN
    AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `m:1->num` THEN
    AP_THM_TAC THEN MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  (* the monoid law over Q: the composite has the slash property *)
  SUBGOAL_THEN
   `!gm hm. gm IN congruence_subgroup_0 M /\ hm IN congruence_subgroup_0 M
            ==> (!w (fa:complex->complex) (fb:complex->complex) pa pb.
 modular_form w (gammaH M H) fa /\ modular_form w (gammaH M H) fb /\
 is_integral_qexp fa pa /\ is_integral_qexp fb pb /\
 ~(int_series_c rational_field pb = ring_0 (laurent_field rational_field))
 ==> laurent_coeffmap (rational_field,complex_ring) Cx
 (((sg:mat2->(((1->num)->real)#((1->num)->real)->bool)->(((1->num)->
   real)#((1->num)->real)->bool)) gm o sg hm) (ring_div (laurent_field
     rational_field)
 (int_series_c rational_field pa)
 (int_series_c rational_field pb))) =
 ring_div (laurent_field complex_ring)
 (laurent_embed complex_ring
 (\m:1->num. qcoefficient (&1)
  (modular_slash (&w) (ring_matrix_mul integer_ring gm hm) fa) (m one)))
 (laurent_embed complex_ring
 (\m:1->num. qcoefficient (&1)
  (modular_slash (&w) (ring_matrix_mul integer_ring gm hm) fb) (m one))))`
  (LABEL_TAC "pqmul") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_matrix_mul integer_ring gm hm IN
        congruence_subgroup_0 M /\
            ring_matrix_mul integer_ring hm gm IN congruence_subgroup_0 M`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[GAMMA0_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN `gm IN group_carrier modular_group /\
        hm IN group_carrier modular_group` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[GAMMA0_IN_SL2Z]; ALL_TAC] THEN
    SUBGOAL_THEN
     `((ring_matrix_mul integer_ring hm (gm:mat2))$1$1 ==
       (ring_matrix_mul integer_ring gm hm)$1$1) (mod &M)`
    ASSUME_TAC THENL
     [UNDISCH_TAC `gm IN congruence_subgroup_0 M` THEN
      UNDISCH_TAC `hm IN congruence_subgroup_0 M` THEN
      MAP_EVERY (fun t -> STRUCT_CASES_TAC(ISPEC t (cases "mat2")))
       [`gm:mat2`; `hm:mat2`] THEN
      REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2; INTEGER_MATRIX_MUL_MAT2;
                  RING_MAT2_COMPONENT] THEN CONV_TAC INTEGER_RULE;
      ALL_TAC] THEN
    MAP_EVERY (fun (t,l) -> USE_THEN "sg" (MP_TAC o SPEC t) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC l)))
     [`gm:mat2`,"pgg"; `hm:mat2`,"phh"] THEN
    MAP_EVERY X_GEN_TAC [`w:num`; `fa:complex->complex`;
      `fb:complex->complex`; `pa:(1->num)->int`; `pb:(1->num)->int`] THEN
    STRIP_TAC THEN REWRITE_TAC[o_THM] THEN
    MP_TAC(ISPECL [`M:num`; `H:num->bool`; `w:num`; `fa:complex->complex`;
                   `pa:(1->num)->int`; `hm:mat2`]
      GAMMAH_SLASH_INTEGRAL_QEXP_CMUL) THEN
    MP_TAC(ISPECL [`M:num`; `H:num->bool`; `w:num`; `fb:complex->complex`;
                   `pb:(1->num)->int`; `hm:mat2`]
      GAMMAH_SLASH_INTEGRAL_QEXP_CMUL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `D':int` (X_CHOOSE_THEN `g1:complex->complex`
      (X_CHOOSE_THEN `q1:(1->num)->int` STRIP_ASSUME_TAC))) THEN
    DISCH_THEN(X_CHOOSE_THEN `D:int` (X_CHOOSE_THEN `f1:complex->complex`
      (X_CHOOSE_THEN `p1:(1->num)->int` STRIP_ASSUME_TAC))) THEN
    ABBREV_TAC `c = Cx(real_of_int D') * Cx(real_of_int D)` THEN
    SUBGOAL_THEN `~(c = Cx(&0))` ASSUME_TAC THENL
     [EXPAND_TAC "c" THEN REWRITE_TAC[COMPLEX_ENTIRE; CX_INJ] THEN
      REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `modular_form w (gammaH M H) (modular_slash (&w) hm (fa:complex->complex))
         /\
      modular_form w (gammaH M H) (modular_slash (&w) hm (fb:complex->complex))
          /\
      modular_form w (gammaH M H)
        (modular_slash (&w) gm (modular_slash (&w) hm (fa:complex->complex)))
            /\
      modular_form w (gammaH M H)
        (modular_slash (&w) gm (modular_slash (&w) hm (fb:complex->complex)))`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN
      REPEAT(MATCH_MP_TAC MODULAR_FORM_GAMMAH_SLASH_GAMMA0 THEN
             ASM_REWRITE_TAC[]);
      ALL_TAC] THEN
    SUBGOAL_THEN
     `qexp1 (fa:complex->complex) /\ qexp1 (fb:complex->complex) /\
      qexp1 (f1:complex->complex) /\ qexp1 (g1:complex->complex) /\
      qexp1 (modular_slash (&w) hm (fa:complex->complex)) /\
      qexp1 (modular_slash (&w) hm (fb:complex->complex)) /\
      qexp1
          (modular_slash (&w) gm (modular_slash (&w) hm (fa:complex->complex)))
              /\
      qexp1
          (modular_slash (&w) gm
           (modular_slash (&w) hm (fb:complex->complex)))`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
      EXISTS_TAC `w:num` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `modular_form w (gammaH M H)
        (\z. c * modular_slash (&w) hm (fa:complex->complex) z) /\
      modular_form w (gammaH M H)
        (\z. c * modular_slash (&w) hm (fb:complex->complex) z)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC MODULAR_FORM_CMUL THEN REWRITE_TAC[ETA_AX] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`fa:complex->complex`; `fb:complex->complex`;
                   `pa:(1->num)->int`; `pb:(1->num)->int`]
      LAURENT_COEFFMAP_CX_INTEGRAL_RATIO) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    SUBGOAL_THEN
     `~(!n. qcoefficient (&1) (modular_slash (&w) hm (fb:complex->complex)) n =
        Cx(&0))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC FORM_SLASH_QCOEFF_NONZERO THEN
      EXISTS_TAC `gammaH M H` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~(!n. qcoefficient (&1)
        (modular_slash (&w) gm (modular_slash (&w) hm (fb:complex->complex))) n
            =
           Cx(&0))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC FORM_SLASH_QCOEFF_NONZERO THEN
      EXISTS_TAC `gammaH M H` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `qcoefficient (&1) (\z. c * modular_slash (&w) hm (fa:complex->complex) z)
         =
      qcoefficient (&1) (\z. Cx(real_of_int D') * f1 z) /\
      qcoefficient (&1) (\z. c * modular_slash (&w) hm (fb:complex->complex) z)
          =
      qcoefficient (&1) (\z. Cx(real_of_int D) * g1 z)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
      REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[] THEN EXPAND_TAC "c" THEN CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `is_integral_qexp (\z. c * modular_slash (&w) hm (fa:complex->complex) z)
        (\m:1->num. D' * (p1:(1->num)->int) m) /\
      is_integral_qexp (\z. c * modular_slash (&w) hm (fb:complex->complex) z)
        (\m:1->num. D * (q1:(1->num)->int) m)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(ISPECL [`f1:complex->complex`; `p1:(1->num)->int`; `D':int`]
          IS_INTEGRAL_QEXP_INT_CMUL);
        MP_TAC(ISPECL [`g1:complex->complex`; `q1:(1->num)->int`; `D:int`]
          IS_INTEGRAL_QEXP_INT_CMUL)] THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[IS_INTEGRAL_QEXP] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~(int_series_c rational_field (\m:1->num. D * (q1:(1->num)->int) m) =
        ring_0 (laurent_field rational_field))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`\z. c * modular_slash (&w) hm (fb:complex->complex) z`;
                     `\m:1->num. D * (q1:(1->num)->int) m`]
        INT_SERIES_C_RATIONAL_EQ_0_QCOEFF) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      MP_TAC(ISPECL
             [`c:complex`; `modular_slash (&w) hm (fb:complex->complex)`]
        QEXP1_CMUL) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o CONJUNCT2)]
        THEN
      ASM_REWRITE_TAC[COMPLEX_ENTIRE];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(sg:mat2->(((1->num)->real)#((1->num)->real)->bool)->(((1->num)->
       real)#((1->num)->real)->bool)) hm (ring_div (laurent_field
         rational_field)
 (int_series_c rational_field pa)
 (int_series_c rational_field pb)) =
      ring_div (laurent_field rational_field)
 (int_series_c rational_field (\m:1->num. D' * (p1:(1->num)->int) m))
 (int_series_c rational_field (\m:1->num. D * (q1:(1->num)->int) m))`
    SUBST1_TAC THENL
     [USE_THEN "c6q" MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC [`w:num`; `fa:complex->complex`;
        `fb:complex->complex`; `\z. c *
            modular_slash (&w) hm (fa:complex->complex) z`;
        `\z. c * modular_slash (&w) hm (fb:complex->complex) z`; `c:complex`]
        THEN
      ASM_SIMP_TAC[MODULAR_FORM_CMUL];
      ALL_TAC] THEN
    USE_THEN "pgg" (MP_TAC o SPECL [`w:num`;
      `\z. c * modular_slash (&w) hm (fa:complex->complex) z`;
      `\z. c * modular_slash (&w) hm (fb:complex->complex) z`;
      `\m:1->num. D' * (p1:(1->num)->int) m`;
      `\m:1->num. D * (q1:(1->num)->int) m`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[MODULAR_FORM_CMUL]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[SLASH_CMUL; ETA_AX] THEN
    MP_TAC(ISPECL [`c:complex`;
      `modular_slash (&w) gm (modular_slash (&w) hm (fa:complex->complex))`;
      `modular_slash (&w) gm (modular_slash (&w) hm (fb:complex->complex))`]
      LAURENT_EMBED_QCOEFF_RATIO_CMUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN
     `!u:complex->complex. modular_form w (gammaH M H) u
        ==> qcoefficient (&1) (modular_slash (&w) gm (modular_slash (&w) hm u))
            =
            qcoefficient (&1)
                (modular_slash (&w) (ring_matrix_mul integer_ring gm hm) u)`
    (fun th -> ASM_SIMP_TAC[th]) THEN
    REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `qcoefficient (&1)
         (modular_slash (&w) (ring_matrix_mul integer_ring hm (gm:mat2))
          (u:complex->complex))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
      ASM_SIMP_TAC[SLASH_MUL_SL2Z];
      MATCH_MP_TAC GAMMA1_FORM_SLASH_GAMMA0_A_CONG THEN
      EXISTS_TAC `M:num` THEN
      ASM_MESON_TAC[MODULAR_FORM_GAMMAH_IMP_GAMMA1]];
    ALL_TAC] THEN
  (* the identity has the slash property for gammaH and for -I *)
  SUBGOAL_THEN
   `!w (u:complex->complex) A z.
      modular_form w (gammaH M H) u /\ A IN gammaH M H /\ z IN upper_halfplane
      ==> modular_slash (&w) A u z = u z`
  ASSUME_TAC THENL
   [REWRITE_TAC[MODULAR_FORM_ALT; modular_form_mult] THEN
    MESON_TAC[COMPLEX_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!gm. gm IN gammaH M H ==> (!w (fa:complex->complex) (fb:complex->complex)
     pa pb.
 modular_form w (gammaH M H) fa /\ modular_form w (gammaH M H) fb /\
 is_integral_qexp fa pa /\ is_integral_qexp fb pb /\
 ~(int_series_c rational_field pb = ring_0 (laurent_field rational_field))
 ==> laurent_coeffmap (rational_field,complex_ring) Cx
 ((I:(((1->num)->real)#((1->num)->real)->bool)->(((1->num)->real)#((1->num)->
   real)->bool)) (ring_div (laurent_field rational_field)
 (int_series_c rational_field pa)
 (int_series_c rational_field pb))) =
 ring_div (laurent_field complex_ring)
 (laurent_embed complex_ring
 (\m:1->num. qcoefficient (&1) (modular_slash (&w) gm fa) (m one)))
 (laurent_embed complex_ring
 (\m:1->num. qcoefficient (&1) (modular_slash (&w) gm fb) (m one))))`
  (LABEL_TAC "pqh") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MAP_EVERY X_GEN_TAC [`w:num`; `fa:complex->complex`;
      `fb:complex->complex`; `pa:(1->num)->int`; `pb:(1->num)->int`] THEN
    STRIP_TAC THEN REWRITE_TAC[I_THM] THEN
    MP_TAC(ISPECL [`fa:complex->complex`; `fb:complex->complex`;
                   `pa:(1->num)->int`; `pb:(1->num)->int`]
      LAURENT_COEFFMAP_CX_INTEGRAL_RATIO) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    SUBGOAL_THEN
     `qcoefficient (&1) (modular_slash (&w) gm (fa:complex->complex)) =
         qcoefficient (&1) fa /\
      qcoefficient (&1) (modular_slash (&w) gm (fb:complex->complex)) =
          qcoefficient (&1) fb`
    (fun th -> REWRITE_TAC[th]) THEN
    CONJ_TAC THEN MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!w (fa:complex->complex) (fb:complex->complex) pa pb.
 modular_form w (gammaH M H) fa /\ modular_form w (gammaH M H) fb /\
 is_integral_qexp fa pa /\ is_integral_qexp fb pb /\
 ~(int_series_c rational_field pb = ring_0 (laurent_field rational_field))
 ==> laurent_coeffmap (rational_field,complex_ring) Cx
 ((I:(((1->num)->real)#((1->num)->real)->bool)->(((1->num)->real)#((1->num)->
   real)->bool)) (ring_div (laurent_field rational_field)
 (int_series_c rational_field pa)
 (int_series_c rational_field pb))) =
 ring_div (laurent_field complex_ring)
 (laurent_embed complex_ring
 (\m:1->num. qcoefficient (&1)
  (modular_slash (&w) (mat2_neg (ring_matrix_1 integer_ring)) fa) (m one)))
 (laurent_embed complex_ring
 (\m:1->num. qcoefficient (&1)
  (modular_slash (&w) (mat2_neg (ring_matrix_1 integer_ring)) fb) (m one))))`
  (LABEL_TAC "pqneg") THENL
   [MAP_EVERY X_GEN_TAC [`w:num`; `fa:complex->complex`;
      `fb:complex->complex`; `pa:(1->num)->int`; `pb:(1->num)->int`] THEN
    STRIP_TAC THEN REWRITE_TAC[I_THM] THEN
    MP_TAC(ISPECL [`fa:complex->complex`; `fb:complex->complex`;
                   `pa:(1->num)->int`; `pb:(1->num)->int`]
      LAURENT_COEFFMAP_CX_INTEGRAL_RATIO) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    SUBGOAL_THEN
     `!u:complex->complex.
        modular_slash (&w) (mat2_neg (ring_matrix_1 integer_ring)) u =
            \z. (--Cx(&1)) pow w * u z`
    (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[FUN_EQ_THM; SLASH_NEG; SLASH_ID]; ALL_TAC] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC LAURENT_EMBED_QCOEFF_RATIO_CMUL THEN
    ASM_REWRITE_TAC[COMPLEX_POW_EQ_0; COMPLEX_NEG_EQ_0; CX_INJ;
                    REAL_OF_NUM_EQ; ARITH_EQ] THEN
    CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
    EXISTS_TAC `w:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* S3: uniqueness of the slash automorphism over Q *)
  SUBGOAL_THEN
   `!gm (s:(((1->num)->real)#((1->num)->real)->bool)->(((1->num)->real)#((1->
     num)->real)->bool)) s'.
      s IN group_carrier
 (galois_group(rational_field,qexp_function_field_c rational_field
               (gammaH M H))
  (laurent_const rational_field)) /\ s' IN group_carrier
 (galois_group(rational_field,qexp_function_field_c rational_field
               (gammaH M H))
  (laurent_const rational_field)) /\
      (!w (fa:complex->complex) (fb:complex->complex) pa pb.
 modular_form w (gammaH M H) fa /\ modular_form w (gammaH M H) fb /\
 is_integral_qexp fa pa /\ is_integral_qexp fb pb /\
 ~(int_series_c rational_field pb = ring_0 (laurent_field rational_field))
 ==> laurent_coeffmap (rational_field,complex_ring) Cx
 (s (ring_div (laurent_field rational_field)
 (int_series_c rational_field pa)
 (int_series_c rational_field pb))) =
 ring_div (laurent_field complex_ring)
 (laurent_embed complex_ring
 (\m:1->num. qcoefficient (&1) (modular_slash (&w) gm fa) (m one)))
 (laurent_embed complex_ring
 (\m:1->num. qcoefficient (&1) (modular_slash (&w) gm fb) (m one)))) /\
     (!w (fa:complex->
   complex) (fb:complex->complex) pa pb.
 modular_form w (gammaH M H) fa /\ modular_form w (gammaH M H) fb /\
 is_integral_qexp fa pa /\ is_integral_qexp fb pb /\
 ~(int_series_c rational_field pb = ring_0 (laurent_field rational_field))
 ==> laurent_coeffmap (rational_field,complex_ring) Cx
 (s' (ring_div (laurent_field rational_field)
 (int_series_c rational_field pa)
 (int_series_c rational_field pb))) =
 ring_div (laurent_field complex_ring)
 (laurent_embed complex_ring
 (\m:1->num. qcoefficient (&1) (modular_slash (&w) gm fa) (m one)))
 (laurent_embed complex_ring
 (\m:1->num. qcoefficient (&1) (modular_slash (&w) gm fb) (m one))))
      ==> s = s'`
  (LABEL_TAC "uniq") THENL
   [REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "p1") (LABEL_TAC "p2")))) THEN
    MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_AUT_EQ_ON_INT_RATIOS THEN
    EXISTS_TAC `gammaH M H` THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`w:num`; `fa:complex->complex`;
      `fb:complex->complex`; `pa:(1->num)->int`; `pb:(1->num)->int`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`rational_field`; `complex_ring`; `Cx`]
      LAURENT_COEFFMAP_INJECTIVE) THEN
    ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; FIELD_COMPLEX_RING] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MAP_EVERY (fun l -> USE_THEN l (MP_TAC o SPECL
     [`w:num`; `fa:complex->complex`; `fb:complex->complex`;
      `pa:(1->num)->int`; `pb:(1->num)->int`])) ["rin"; "p1"; "p2"] THEN
    REPEAT(ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC]) THEN
    ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_GALOIS_GROUP]) THEN
    ASM_SMT_TAC[SUBSET; PERMUTES_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(I:(((1->num)->real)#((1->num)->real)->bool)->(((1->num)->real)#((1->
     num)->real)->bool)) IN group_carrier
 (galois_group(rational_field,qexp_function_field_c rational_field (gammaH M H))
  (laurent_const rational_field))`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_GALOIS_GROUP; PERMUTES_I; RING_AUTOMORPHISM_I; I_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!gm hm. gm IN congruence_subgroup_0 M /\ hm IN congruence_subgroup_0 M
            ==> sg (ring_matrix_mul integer_ring gm hm) =
                (sg gm:(((1->num)->real)#((1->num)->
              real)->bool)->(((1->num)->real)#((1->num)->real)->bool)) o sg hm`
  (LABEL_TAC "mul") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ring_matrix_mul integer_ring (gm:mat2) hm IN
        congruence_subgroup_0 M` ASSUME_TAC THENL
     [ASM_SMT_TAC[GAMMA0_MUL]; ALL_TAC] THEN
    MAP_EVERY (fun t -> USE_THEN "sg" (MP_TAC o SPEC t) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC])
     [`gm:mat2`; `hm:mat2`; `ring_matrix_mul integer_ring (gm:mat2) (hm:mat2)`]
     THEN
    USE_THEN "pqmul" (MP_TAC o SPECL [`gm:mat2`; `hm:mat2`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    USE_THEN "uniq" MATCH_MP_TAC THEN
    EXISTS_TAC `ring_matrix_mul integer_ring (gm:mat2) (hm:mat2)` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC GALOIS_GROUP_COMPOSE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!gm. gm IN gammaH M H ==> (sg:mat2->(((1->num)->real)#((1->
    num)->real)->bool)->(((1->num)->real)#((1->num)->real)->bool)) gm = I`
  (LABEL_TAC "sgh") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `gm IN congruence_subgroup_0 M` ASSUME_TAC THENL
     [ASM_SMT_TAC[GAMMAH_SUBSET_GAMMA0; SUBSET]; ALL_TAC] THEN
    USE_THEN "sg" (MP_TAC o SPEC `gm:mat2`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "pqh" (MP_TAC o SPEC `gm:mat2`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    USE_THEN "uniq" MATCH_MP_TAC THEN EXISTS_TAC `gm:mat2` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(sg:mat2->(((1->num)->real)#((1->num)->real)->bool)->(((1->
    num)->real)#((1->num)->real)->bool))
        (mat2_neg (ring_matrix_1 integer_ring)) = I`
  (LABEL_TAC "sgneg") THENL
   [USE_THEN "sg" (MP_TAC o SPEC `mat2_neg (ring_matrix_1 integer_ring)`) THEN
    REWRITE_TAC[MAT2_NEG_ID_IN_GAMMA0] THEN STRIP_TAC THEN
    USE_THEN "uniq" MATCH_MP_TAC THEN
    EXISTS_TAC `mat2_neg (ring_matrix_1 integer_ring)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "uniq" (K ALL_TAC) THEN
  (* base change to k *)
  SUBGOAL_THEN
   `laurent_base_change (rational_field,(k:B ring)) h0 (qexp_function_field_c
     rational_field (gammaH M H)) =
    qexp_function_field_c (k:B ring) (gammaH M H)` (LABEL_TAC "lbc") THENL
   [MATCH_MP_TAC LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!gm. gm IN congruence_subgroup_0 M
         ==> base_change_aut (k:B ring) h0 (qexp_function_field_c
           rational_field (gammaH M H)) ((sg:mat2->(((1->num)->real)#((1->
             num)->real)->bool)->(((1->num)->real)#((1->num)->real)->bool))
               gm) IN
             group_carrier(galois_group(k,qexp_function_field_c (k:B ring)
               (gammaH M H))
                                       (laurent_const k)) /\
             is_base_change_aut_of k h0 (qexp_function_field_c rational_field
               (gammaH M H)) ((sg:mat2->(((1->num)->real)#((1->num)->real)->
                 bool)->(((1->num)->real)#((1->num)->real)->bool)) gm)
               (base_change_aut (k:B ring) h0 (qexp_function_field_c
                 rational_field (gammaH M H)) ((sg:mat2->(((1->num)->
                   real)#((1->num)->real)->bool)->(((1->num)->real)#((1->
                     num)->real)->bool)) gm))`
  (LABEL_TAC "bc") THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN USE_THEN "lbc" (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC BASE_CHANGE_AUT_QEXP_FUNCTION_FIELD_C THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  (* the ratio formula over k *)
  SUBGOAL_THEN
   `!gm w (f:complex->complex) (f':complex->complex)
      (f1:complex->complex) (g1:complex->complex) pf pg pf1 pg1 c.
      gm IN congruence_subgroup_0 M /\ ~(c = Cx(&0)) /\
      modular_form w (gammaH M H) f /\ modular_form w (gammaH M H) f' /\
 is_integral_qexp f pf /\ is_integral_qexp f' pg /\
 ~(int_series_c (k:B ring) pg = ring_0 (laurent_field (k:B ring))) /\
      modular_form w (gammaH M H) f1 /\ modular_form w (gammaH M H) g1 /\
 is_integral_qexp f1 pf1 /\ is_integral_qexp g1 pg1 /\
 ~(int_series_c (k:B ring) pg1 = ring_0 (laurent_field (k:B ring))) /\
      (!z. z IN upper_halfplane ==> f1 z = c * modular_slash (&w) gm f z) /\
      (!z. z IN upper_halfplane ==> g1 z = c * modular_slash (&w) gm f' z)
      ==> base_change_aut (k:B ring) h0 (qexp_function_field_c rational_field
        (gammaH M H)) ((sg:mat2->(((1->num)->real)#((1->num)->real)->bool)->
          (((1->num)->real)#((1->num)->real)->bool)) gm)
            (ring_div (laurent_field k) (int_series_c (k:B ring) pf)
                      (int_series_c (k:B ring) pg)) =
          ring_div (laurent_field k) (int_series_c (k:B ring) pf1)
                   (int_series_c (k:B ring) pg1)`
  (LABEL_TAC "c6k") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_homomorphism(laurent_field rational_field,laurent_field k)
                       (laurent_coeffmap (rational_field,(k:B ring)) h0)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_LAURENT_COEFFMAP THEN
      ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!p. laurent_coeffmap (rational_field,(k:B ring)) h0
            (int_series_c rational_field p) = int_series_c (k:B ring) p`
    (LABEL_TAC "cmi") THENL
     [GEN_TAC THEN MATCH_MP_TAC LAURENT_COEFFMAP_INT_SERIES_C THEN
      ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!p. int_series_c rational_field p =
          ring_0 (laurent_field rational_field) <=>
          int_series_c (k:B ring) p = ring_0 (laurent_field k)`
    (LABEL_TAC "nz") THENL
     [GEN_TAC THEN USE_THEN "cmi" (fun th -> REWRITE_TAC[GSYM th]) THEN
      MP_TAC(ISPECL [`rational_field`; `k:B ring`; `h0:real->B`]
        LAURENT_COEFFMAP_INJECTIVE) THEN
      ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN
      DISCH_THEN(MP_TAC o SPECL [`int_series_c rational_field p`;
                                 `ring_0 (laurent_field rational_field)`]) THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
      ASM_SIMP_TAC[RING_0; INT_SERIES_C_IN_CARRIER; FIELD_RATIONAL_FIELD] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!a b. ring_div (laurent_field k) (int_series_c (k:B ring) a)
       (int_series_c (k:B ring) b) =
            laurent_coeffmap (rational_field,(k:B ring)) h0
             (ring_div (laurent_field rational_field)
 (int_series_c rational_field a)
 (int_series_c rational_field b))`
    (fun th -> REWRITE_TAC[th]) THENL
     [REPEAT GEN_TAC THEN USE_THEN "cmi" (fun th -> REWRITE_TAC[GSYM th]) THEN
      MP_TAC(ISPECL [`laurent_field rational_field`; `laurent_field (k:B ring)`;
                     `laurent_coeffmap (rational_field,(k:B ring)) (h0:real->
                       B)`]
        FIELD_HOMOMORPHISM_DIV) THEN
      ASM_SIMP_TAC[INT_SERIES_C_IN_CARRIER; FIELD_RATIONAL_FIELD];
      ALL_TAC] THEN
    USE_THEN "bc" (MP_TAC o SPEC `gm:mat2`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[is_base_change_aut_of]] THEN
    DISCH_THEN(MP_TAC o SPEC `ring_div (laurent_field rational_field)
 (int_series_c rational_field pf)
 (int_series_c rational_field pg)` o CONJUNCT2) THEN
    ANTS_TAC THENL
     [USE_THEN "rin" MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC [`w:num`; `f:complex->complex`;
                            `f':complex->complex`] THEN
      USE_THEN "nz" (fun th -> REWRITE_TAC[th]) THEN ASM_SIMP_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    AP_TERM_TAC THEN USE_THEN "c6q" MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`w:num`; `f:complex->complex`;
      `f':complex->complex`; `f1:complex->complex`; `g1:complex->complex`;
      `c:complex`] THEN
    USE_THEN "nz" (fun th -> REWRITE_TAC[th]) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `\gm:mat2. base_change_aut (k:B ring) h0 (qexp_function_field_c
    rational_field (gammaH M H)) ((sg:mat2->(((1->num)->real)#((1->num)->
      real)->bool)->(((1->num)->real)#((1->num)->real)->bool)) gm)` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [(* C1 Galois *)
    X_GEN_TAC `gm:mat2` THEN DISCH_TAC THEN
    USE_THEN "bc" (MP_TAC o SPEC `gm:mat2`) THEN ASM_SIMP_TAC[];
    (* C2 monoid law, pointwise *)
    MAP_EVERY X_GEN_TAC [`gm:mat2`; `hm:mat2`; `x:(((1->num)->B)#((1->num)->
      B)->bool)`] THEN
    STRIP_TAC THEN USE_THEN "mul" (fun th -> ASM_SIMP_TAC[th]) THEN
    MP_TAC(ISPECL [`k:B ring`; `h0:real->B`; `qexp_function_field_c
      rational_field (gammaH M H)`;
                   `(sg:mat2->(((1->num)->real)#((1->num)->real)->bool)->
                     (((1->num)->real)#((1->num)->real)->bool)) gm`;
                       `(sg:mat2->(((1->num)->real)#((1->num)->real)->bool)->
                         (((1->num)->real)#((1->num)->real)->bool)) hm`]
      BASE_CHANGE_AUT_COMPOSE) THEN
    ANTS_TAC THENL
     [USE_THEN "lbc" (fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THENL
       [EXISTS_TAC `base_change_aut (k:B ring) h0 (qexp_function_field_c
         rational_field (gammaH M H)) ((sg:mat2->(((1->num)->real)#((1->num)->
           real)->bool)->(((1->num)->real)#((1->num)->real)->bool)) gm)` THEN
        ASM_SIMP_TAC[];
        EXISTS_TAC `base_change_aut (k:B ring) h0 (qexp_function_field_c
          rational_field (gammaH M H)) ((sg:mat2->(((1->num)->real)#((1->
            num)->real)->bool)->(((1->num)->real)#((1->num)->real)->bool))
              hm)` THEN
        ASM_SIMP_TAC[];
        USE_THEN "sg" (MP_TAC o SPEC `hm:mat2`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        REWRITE_TAC[IN_GALOIS_GROUP] THEN SMT_TAC[PERMUTES_IN_IMAGE]];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_THM]];
    (* C3 trivial on gammaH *)
    MAP_EVERY X_GEN_TAC [`gm:mat2`; `x:(((1->num)->B)#((1->num)->B)->bool)`]
      THEN
    STRIP_TAC THEN
    USE_THEN "sgh" (fun th -> ASM_SIMP_TAC[th; BASE_CHANGE_AUT_I; I_THM]);
    (* C4 trivial at -I *)
    X_GEN_TAC `x:(((1->num)->B)#((1->num)->B)->bool)` THEN DISCH_TAC THEN
    USE_THEN "sgneg" SUBST1_TAC THEN ASM_SIMP_TAC[BASE_CHANGE_AUT_I; I_THM];
    (* C5 trivial on the Gamma_0(M) field *)
    MAP_EVERY X_GEN_TAC [`gm:mat2`; `x:(((1->num)->B)#((1->num)->B)->bool)`]
      THEN
    STRIP_TAC THEN
    USE_THEN "bc" (MP_TAC o SPEC `gm:mat2`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[IN_GALOIS_GROUP; ring_automorphism] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_homomorphism(qexp_function_field_c (k:B ring) (congruence_subgroup_0
       M),laurent_field k)
        (base_change_aut (k:B ring) h0 (qexp_function_field_c rational_field
          (gammaH M H)) ((sg:mat2->(((1->num)->real)#((1->num)->real)->bool)->
            (((1->num)->real)#((1->num)->real)->bool)) gm)) /\
      ring_homomorphism(qexp_function_field_c (k:B ring) (congruence_subgroup_0
        M),laurent_field k)
        (I:(((1->num)->B)#((1->num)->B)->bool)->
           (((1->num)->B)#((1->num)->B)->bool))`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN CONJ_TAC THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_SUBFIELD_GENERATED_RESTRICT THEN
      EXISTS_TAC `IMAGE (laurent_const (k:B ring)) (ring_carrier k) UNION
                  int_form_ratios_c k (gammaH M H)` THEN
      REWRITE_TAC[GSYM QEXP_FUNCTION_FIELD_C] THEN
      ASM_SIMP_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM; RING_HOMOMORPHISM_I] THEN
      MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_MONO THEN
      REWRITE_TAC[GAMMAH_SUBSET_GAMMA0];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`laurent_field (k:B ring)`;
      `IMAGE (laurent_const (k:B ring)) (ring_carrier k) UNION
       int_form_ratios_c k (congruence_subgroup_0 M)`;
      `laurent_field (k:B ring)`;
      `base_change_aut (k:B ring) h0 (qexp_function_field_c rational_field
        (gammaH M H)) ((sg:mat2->(((1->num)->real)#((1->num)->real)->bool)->
          (((1->num)->real)#((1->num)->real)->bool)) gm)`;
      `I:(((1->num)->B)#((1->num)->B)->bool)->
         (((1->num)->B)#((1->num)->B)->bool)`]
      RING_HOMOMORPHISMS_EQ_ON_SUBFIELD_GENERATED) THEN
    ASM_REWRITE_TAC[GSYM QEXP_FUNCTION_FIELD_C; I_THM] THEN
    ANTS_TAC THENL [ALL_TAC; DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]
      THEN
    REWRITE_TAC[IN_UNION; IN_IMAGE; INT_FORM_RATIOS_C; IN_ELIM_THM] THEN
    X_GEN_TAC `y:(((1->num)->B)#((1->num)->B)->bool)` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    USE_THEN "c6k" MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`w:num`; `f:complex->complex`;
      `g:complex->complex`; `f:complex->complex`; `g:complex->complex`;
      `Cx(&1)`] THEN
    ASM_SIMP_TAC[CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ; COMPLEX_MUL_LID] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[MODULAR_FORM_ALT; modular_form_mult]) THEN
    ASM_SIMP_TAC[COMPLEX_MUL_LID];
    (* C6 the ratio formula *)
    REPEAT STRIP_TAC THEN USE_THEN "c6k" MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`w:num`; `f:complex->complex`;
      `f':complex->complex`; `f1:complex->complex`; `g1:complex->complex`;
      `c:complex`] THEN
    ASM_REWRITE_TAC[]]);;

prioritize_real();;

the_interface := mf_dazlevel_saved_interface;;
