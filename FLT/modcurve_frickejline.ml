(* ========================================================================= *)
(* The Fricke involution over a base field and the ramification index at     *)
(* the place j = 0 of the j-line. As in modcurve_mazurff.ml and              *)
(* modcurve_jlineplaces.ml: the Fricke involution over a base field is       *)
(* fricke_involution_bar l h n (the base change of fricke_involution_full n  *)
(* along h : Q -> l), the function field is x0_function_field rational_field *)
(* n with Q(j) = x0_function_field rational_field 1 inside it (inclusion I), *)
(* the place j = 0 of the j-line is char_l_geom_place_of_point               *)
(* rational_field (&0), the restriction of a place w is {y | y IN Q(j) /\ y  *)
(* IN w} and its ramification index is ramification_index as in              *)
(* curvekummer.ml. General lemma: a base-change automorphism of an           *)
(* involution of f0 is an involution (BASE_CHANGE_AUT_INVOLUTION, by         *)
(* BASE_CHANGE_AUT_UNIQUE). The Fricke statement holds for every y. No new   *)
(* definitions.                                                              *)
(* ========================================================================= *)

needs "Library/binomial.ml";;
needs "Library/iter.ml";;
needs "Library/prime.ml";;
needs "Library/pocklington.ml";;
needs "Library/wo.ml";;
needs "Library/card.ml";;
needs "Library/ringtheory.ml";;
needs "Library/permutations.ml";;
needs "Library/ring_det.ml";;
needs "Library/matroids.ml";;
needs "Library/fieldtheory.ml";;
needs "Library/products.ml";;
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
needs "Library/frag.ml";;
needs "Library/grouptheory.ml";;
needs "Library/ring_groups.ml";;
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
needs "Library/finite_fields.ml";;
needs "ANT/decomposition.ml";;
needs "ANT/relative_degree.ml";;
needs "ANT/nf_valuation.ml";;
needs "ANT/integrality.ml";;
needs "ANT/dedekind_kummer.ml";;
needs "Algebra/kahler.ml";;
needs "Multivariate/realanalysis.ml";;
needs "Multivariate/moretop.ml";;
needs "Multivariate/cauchy.ml";;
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
needs "Library/integer.ml";;
needs "Library/multiplicative.ml";;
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
needs "Multivariate/gamma.ml";;
needs "Library/agm.ml";;
needs "Examples/mangoldt.ml";;
needs "100/dirichlet.ml";;
needs "100/perfect.ml";;
needs "100/sqrt.ml";;
needs "Multivariate/lpspaces.ml";;
needs "100/fourier.ml";;
needs "FLT/curverestrict.ml";;
needs "FLT/jonediamondcomm.ml";;
needs "FLT/modcurve_basechangegal.ml";;
needs "FLT/modcurve_mazurff.ml";;
needs "FLT/modcurve_frickefull.ml";;
needs "FLT/modcurve_jqcoeff.ml";;
needs "FLT/modcurve_charlplace.ml";;

let modcurve_frickejline_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Base change of an involution.                                             *)
(* ------------------------------------------------------------------------- *)

(* A base-change automorphism s of an involution s0 of f0 (s0 maps f0        *)
(* into f0 and s0 o s0 is the identity on f0) is an involution.              *)
let BASE_CHANGE_AUT_INVOLUTION = prove
 (`!(l:B ring) (h:real->B) f0 s0 s.
        field l /\
        s IN group_carrier
              (galois_group (l,laurent_base_change (rational_field,l) h f0)
                            (laurent_const l)) /\
        is_base_change_aut_of l h f0 s0 s /\
        (!y. y IN ring_carrier f0 ==> s0 y IN ring_carrier f0 /\ s0 (s0 y) = y)
        ==> !x. s (s x) = x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [is_base_change_aut_of]) THEN
  SUBGOAL_THEN
   `(s:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->B)#((1->num)->B)->bool))
    o s = I`
  (fun th -> X_GEN_TAC `x:((1->num)->B)#((1->num)->B)->bool` THEN
             MP_TAC(AP_THM th `x:((1->num)->B)#((1->num)->B)->bool`) THEN
             REWRITE_TAC[o_THM; I_THM]) THEN
  MATCH_MP_TAC BASE_CHANGE_AUT_UNIQUE THEN
  MAP_EVERY EXISTS_TAC
   [`l:B ring`; `h:real->B`;
    `f0:(((1->num)->real)#((1->num)->real)->bool) ring`;
    `I:(((1->num)->real)#((1->num)->real)->bool)->
       (((1->num)->real)#((1->num)->real)->bool)`] THEN
  ASM_REWRITE_TAC[is_base_change_aut_of; o_THM; I_THM] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`galois_group (l,laurent_base_change (rational_field,l) h f0)
                    (laurent_const (l:B ring))`;
      `s:(((1->num)->B)#((1->num)->B)->bool)->
         (((1->num)->B)#((1->num)->B)->bool)`;
      `s:(((1->num)->B)#((1->num)->B)->bool)->
         (((1->num)->B)#((1->num)->B)->bool)`] GROUP_MUL) THEN
    ASM_REWRITE_TAC[GALOIS_GROUP];
    MP_TAC(ISPEC
     `galois_group (l,laurent_base_change (rational_field,l) h f0)
                   (laurent_const (l:B ring))` GROUP_ID) THEN
    REWRITE_TAC[GALOIS_GROUP];
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The Fricke involution of the base-changed function field.                 *)
(* ------------------------------------------------------------------------- *)

(* The Fricke involution over l is an                                        *)
(* involution.                                                               *)
let FRICKE_INVOLUTION_BAR_APPLY_APPLY = prove
 (`!(l:B ring) (h:real->B) n y.
        field l /\ ring_homomorphism(rational_field,l) h /\ ~(n = 0)
        ==> fricke_involution_bar l h n (fricke_involution_bar l h n y) = y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[fricke_involution_bar] THEN
  MP_TAC(ISPECL [`l:B ring`; `h:real->B`;
                 `x0_function_field_full rational_field n`;
                 `fricke_involution_full n`]
    BASE_CHANGE_AUT_IN_GALOIS_GROUP) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[X0_FULL_SUBFIELD; FIELD_RATIONAL_FIELD;
                 X0_FULL_SUBRING_GENERATED] THEN
    REWRITE_TAC[fricke_involution_full] THEN COND_CASES_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SELECT_RULE) THEN
      REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM] THEN SMT_TAC[];
      REWRITE_TAC[RING_AUTOMORPHISM_I]];
    STRIP_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `h:real->B`;
                 `x0_function_field_full rational_field n`;
                 `fricke_involution_full n`;
                 `base_change_aut (l:B ring) h
                   (x0_function_field_full rational_field n)
                   (fricke_involution_full n)`]
    BASE_CHANGE_AUT_INVOLUTION) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `z:((1->num)->real)#((1->num)->real)->bool` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[FRICKE_INVOLUTION_FULL_APPLY_APPLY] THEN
    MP_TAC(SPEC `n:num` FRICKE_INVOLUTION_FULL_GALOIS) THEN
    REWRITE_TAC[IN_GALOIS_GROUP] THEN
    DISCH_THEN(fun th -> ASM_REWRITE_TAC[MATCH_MP PERMUTES_IN_IMAGE
                                          (CONJUNCT1 th)]);
    DISCH_THEN(fun th -> REWRITE_TAC[th])]);;

(* ------------------------------------------------------------------------- *)
(* The ramification index over the place j = 0.                              *)
(* ------------------------------------------------------------------------- *)

the_interface := modcurve_frickejline_saved_interface;;
