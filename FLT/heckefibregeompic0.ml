(* ========================================================================= *)
(* The Hecke fibre map on Pic0 of the geometric level-N modular curve in     *)
(* characteristic q (k algebraically closed of characteristic q prime):      *)
(* the q-expansion Frobenius on x0_function_field k N, orders of its         *)
(* images, surjectivity of the Frobenius on places, Frobenius push           *)
(* forward and pull back of principal divisors, and the induced map          *)
(* hecke_fibre_geom_level_pic0 on degree-0 classes with its representative   *)
(* lemma.                                                                    *)
(* Numeral priority: num, pinned after the needs;                            *)
(* prioritize_real at the end and the interface is restored as the last      *)
(* line.                                                                     *)
(* ========================================================================= *)
(* Pruned for this repository: 6 of the 12 theorems of this file are kept.   *)

let heckefibregeompic0_saved_interface = !the_interface;;

needs "Library/binomial.ml";;
needs "Library/iter.ml";;
needs "Library/prime.ml";;
needs "Library/pocklington.ml";;
needs "Library/wo.ml";;
needs "Library/card.ml";;
needs "Library/ringtheory.ml";;
needs "Library/matroids.ml";;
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
needs "100/sqrt.ml";;
needs "Multivariate/lpspaces.ml";;
needs "100/fourier.ml";;
needs "100/perfect.ml";;
needs "Elliptic/diophantine.ml";;
needs "Elliptic/nfdioph.ml";;
needs "Elliptic/nfheight.ml";;
needs "Elliptic/ecisog.ml";;
needs "Elliptic/mordell.ml";;
needs "Elliptic/nagell.ml";;
needs "Elliptic/flt4.ml";;
needs "Elliptic/ecreduce.ml";;
needs "Elliptic/congruent.ml";;
needs "Elliptic/eisenstein.ml";;
needs "Elliptic/flt3.ml";;
needs "Elliptic/euler.ml";;
needs "Elliptic/eds.ml";;
needs "Elliptic/mwheight.ml";;
needs "Elliptic/descent2.ml";;
needs "Elliptic/posdef.ml";;
needs "Elliptic/descent3.ml";;
needs "Elliptic/ecrank.ml";;
needs "Elliptic/ectorsion.ml";;
needs "Elliptic/mordellweil.ml";;
needs "Elliptic/nfmw.ml";;
needs "Elliptic/nfcanheight.ml";;
needs "Elliptic/edsval.ml";;
needs "Elliptic/frey.ml";;
needs "Elliptic/minimal.ml";;
needs "Elliptic/mordell3.ml";;
needs "Elliptic/sylvester.ml";;
needs "Elliptic/kodaira.ml";;
needs "Elliptic/nfreduce.ml";;
needs "Algebra/powseries.ml";;
needs "Elliptic/formalgroup.ml";;
needs "Elliptic/ectatepar.ml";;
needs "Elliptic/ecaddlaws.ml";;
needs "Elliptic/ectateseries.ml";;
needs "Library/sl2z.ml";;
needs "Algebra/hopf.ml";;
needs "100/green.ml";;
needs "Elliptic/ecjinv.ml";;
prioritize_num();;
needs "FLT/curvecomplex.ml";;
needs "FLT/curvebcreduction.ml";;
needs "FLT/curvepic0finite.ml";;
needs "FLT/laurentfield.ml";;
needs "FLT/modcurve_laurent.ml";;
needs "FLT/modcurve_x0.ml";;
needs "FLT/modcurve_jq.ml";;
prioritize_complex();;
needs "FLT/modcurve_phi.ml";;
needs "FLT/curveplace.ml";;
needs "FLT/curveresidue.ml";;
needs "FLT/curverestrict.ml";;
needs "FLT/curvefundid.ml";;
needs "FLT/curvepushpull.ml";;
needs "FLT/curvefrobfixed.ml";;
needs "FLT/jzerohecke.ml";;
needs "FLT/modcurve_heckebar.ml";;
needs "FLT/modcurve_heckediv.ml";;
needs "FLT/modcurve_heckeprime.ml";;
needs "FLT/modcurve_frickefull.ml";;
type_invention_error := false;;
needs "FLT/modcurve_primcoset.ml";;
needs "FLT/modcurve_cosetsep.ml";;
needs "FLT/modcurve_unitseries.ml";;
needs "FLT/mf_cyclorational.ml";;
needs "FLT/modcurve_phigensum.ml";;
needs "FLT/modcurve_jqintegral.ml";;
needs "FLT/modcurve_cosetqparam.ml";;
needs "FLT/modcurve_jqgamma0.ml";;
needs "FLT/laurentpowserresidue.ml";;
type_invention_error := false;;
needs "FLT/modcurve_cosetconjtransfer.ml";;
needs "FLT/modcurve_frickefullnz.ml";;
needs "FLT/modcurve_heckeswapgeom.ml";;
type_invention_error := false;;
needs "FLT/modcurve_jqfield.ml";;
needs "FLT/modcurve_unitseriesfull.ml";;
type_invention_error := false;;
prioritize_real();;
prioritize_num();;
needs "FLT/polyrange.ml";;
needs "FLT/modcurve_relfinqexp.ml";;
type_invention_error := false;;
prioritize_complex();;
needs "FLT/mf_gammah.ml";;
needs "FLT/modcurve_bcconstants.ml";;
needs "FLT/modcurve_mazurff.ml";;
needs "FLT/modcurve_frobplaces.ml";;
needs "FLT/modcurve_gluedata.ml";;
needs "FLT/modcurve_placespecdef.ml";;
prioritize_real();;
needs "FLT/modcurve_placespecalgclosed.ml";;
needs "FLT/modcurve_gluedata.ml";;
needs "FLT/modcurve_heckefibregeom.ml";;
type_invention_error := false;;
needs "FLT/heckebetaram.ml";;
needs "FLT/modcurve_ffbar.ml";;
needs "FLT/frobplacesfixedsq.ml";;
needs "FLT/ecssjperfect.ml";;
needs "FLT/modcurve_heckeprime.ml";;
needs "FLT/curvepushpull.ml";;
type_invention_error := false;;
needs "FLT/curvelocalplaces.ml";;
type_invention_error := false;;
needs "FLT/modcurve_affinebaseint.ml";;
type_invention_error := false;;
needs "FLT/valuationsuptop.ml";;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/modcurve_jbarchart.ml";;
type_invention_error := false;;
needs "FLT/fibremodelcentre.ml";;
type_invention_error := false;;
needs "FLT/fibremodelspplace.ml";;
type_invention_error := false;;
needs "FLT/placespecredlevel.ml";;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/jzerofrobmodl.ml";;
type_invention_error := true;;

prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The q-expansion Frobenius laurent_qexpand k q is a field extension of     *)
(* x0_function_field k N into itself (k a field of characteristic q).        *)
(* ------------------------------------------------------------------------- *)

let X0_FUNCTION_FIELD_EXTENSION_LAURENT_QEXPAND = prove
 (`!(k:A ring) q N.
     field k /\ prime q /\ ring_char k = q /\ ~(N = 0)
     ==> field_extension (x0_function_field k N,x0_function_field k N)
                         (laurent_qexpand k q)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  SUBGOAL_THEN
   `field_extension (k,x0_function_field (k:A ring) N) (laurent_const k)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[X0_FUNCTION_FIELD_EXTENSION]; ALL_TAC] THEN
  SUBGOAL_THEN `field(x0_function_field (k:A ring) N)` ASSUME_TAC THENL
   [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(x0_function_field k N,x0_function_field (k:A ring) N)
      (laurent_qexpand k q)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`x0_function_field (k:A ring) N`; `laurent_field (k:A ring)`;
      `ring_carrier(x0_function_field (k:A ring) N)`;
      `laurent_qexpand (k:A ring) q`] RING_HOMOMORPHISM_INTO_SUBRING) THEN
    REWRITE_TAC[x0_function_field; SUBRING_GENERATED_BY_SUBFIELD_GENERATED] THEN
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBFIELD_GENERATED THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; GSYM x0_function_field] THEN
      ASM_MESON_TAC[X0_FUNCTION_FIELD_QEXPAND_CHAR]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[field_extension] THEN
  MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
  ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[TRIVIAL_RING_10; field]);;

(* ------------------------------------------------------------------------- *)
(* Coefficientwise q-th powers and laurent_qexpand k q: on x0_function_field *)
(* k N the q-expansion of the coefficientwise q-th power is the q-th power;  *)
(* q-th powers are q-expansions, and for k perfect q-expansions are q-th     *)
(* powers.                                                                   *)
(* ------------------------------------------------------------------------- *)

let X0_FUNCTION_FIELD_QEXPAND_COEFFMAP_FROBENIUS = prove
 (`!(k:A ring) q N x.
     field k /\ prime q /\ ring_char k = q /\ ~(N = 0) /\
     x IN ring_carrier(x0_function_field k N)
     ==> laurent_qexpand k q (laurent_coeffmap (k,k) (\c. ring_pow k c q) x) =
         ring_pow (x0_function_field k N) x q`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `x IN ring_carrier(laurent_field (k:A ring))` ASSUME_TAC THENL
   [ASM_SMT_TAC[x0_function_field; RING_CARRIER_SUBFIELD_GENERATED_SUBSET;
                  SUBSET];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  REWRITE_TAC[x0_function_field; RING_POW_SUBFIELD_GENERATED] THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`;
                 `x:((1->num)->A)#((1->num)->A)->bool`]
    LAURENT_POW_CHAR_QEXPAND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC LAURENT_COEFFMAP_QEXPAND THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC `k:A ring` RING_ENDOMORPHISM_FROBENIUS) THEN
  ASM_REWRITE_TAC[ring_endomorphism]);;

let X0_FUNCTION_FIELD_LAURENT_QEXPAND_POW_MEM_RANGE = prove
 (`!(k:A ring) q N x.
     field k /\ prime q /\ ring_char k = q /\ ~(N = 0) /\
     x IN ring_carrier(x0_function_field k N)
     ==> ?y. y IN ring_carrier(x0_function_field k N) /\
             laurent_qexpand k q y = ring_pow (x0_function_field k N) x q`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `laurent_coeffmap (k,k) (\c:A. ring_pow k c q) x` THEN
  ASM_SIMP_TAC[X0_FUNCTION_FIELD_COEFFMAP_FROBENIUS_IN;
               X0_FUNCTION_FIELD_QEXPAND_COEFFMAP_FROBENIUS]);;

let X0_FUNCTION_FIELD_LAURENT_QEXPAND_MEM_RANGE_POW = prove
 (`!(k:A ring) q N y.
     perfect_field k /\ prime q /\ ring_char k = q /\ ~(N = 0) /\
     y IN ring_carrier(x0_function_field k N)
     ==> ?x. x IN ring_carrier(x0_function_field k N) /\
             laurent_qexpand k q y = ring_pow (x0_function_field k N) x q`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`]
    X0_FUNCTION_FIELD_COEFFMAP_FROBENIUS_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(y:((1->num)->A)#((1->num)->A)->bool) IN
    IMAGE (laurent_coeffmap (k,k) (\c:A. ring_pow k c q))
          (ring_carrier(x0_function_field k N))`
  MP_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[IN_IMAGE]] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:((1->num)->A)#((1->num)->A)->bool`
    STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `x:((1->num)->A)#((1->num)->A)->bool` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC X0_FUNCTION_FIELD_QEXPAND_COEFFMAP_FROBENIUS THEN
  ASM_SMT_TAC[perfect_field]);;

(* ========================================================================= *)
(* ord_w (laurent_qexpand g) = q * ord_(frob w) g (via the restriction of    *)
(* w along laurent_qexpand and ramification index q).                        *)
(* ========================================================================= *)

let CURVE_ORD_LAURENT_QEXPAND_EQ_MUL = prove
 (`!(k:A ring) q N w g.
     perfect_field k /\ prime q /\ ring_char k = q /\ ~(N = 0) /\
     curve_place (k,x0_function_field k N) (laurent_const k) w /\
     g IN ring_carrier(x0_function_field k N)
     ==> curve_ord (x0_function_field k N) w (laurent_qexpand k q g) =
         &q * curve_ord (x0_function_field k N)
                        (frob_on_places_geom_level k q N w) g`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[perfect_field]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  SUBGOAL_THEN
   `field_extension (k,x0_function_field (k:A ring) N) (laurent_const k)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[X0_FUNCTION_FIELD_EXTENSION]; ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension (x0_function_field k N,x0_function_field (k:A ring) N)
                    (laurent_qexpand k q)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[X0_FUNCTION_FIELD_EXTENSION_LAURENT_QEXPAND]; ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_place (k,x0_function_field k N) (laurent_const k)
      (frob_on_places_geom_level (k:A ring) q N w)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_PLACE_FROB_ON_PLACES_GEOM_LEVEL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_place (k,x0_function_field k N)
      (laurent_qexpand k q o laurent_const (k:A ring)) w`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `x0_function_field (k:A ring) N`;
      `laurent_qexpand k q o laurent_const (k:A ring)`;
      `laurent_const (k:A ring)`] CURVE_PLACE_CONG) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[o_THM] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC LAURENT_QEXPAND_CONST THEN ASM_REWRITE_TAC[];
      DISCH_THEN(fun th -> ASM_REWRITE_TAC[CONJUNCT1 th])];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier(x0_function_field (k:A ring) N)
        ==> (laurent_qexpand k q y IN w <=>
             y IN frob_on_places_geom_level k q N w)`
  ASSUME_TAC THENL
   [REWRITE_TAC[frob_on_places_geom_level; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `x0_function_field (k:A ring) N`;
    `x0_function_field (k:A ring) N`; `laurent_const (k:A ring)`;
    `laurent_qexpand (k:A ring) q`;
    `frob_on_places_geom_level (k:A ring) q N w`;
    `w:(((1->num)->A)#((1->num)->A)->bool)->bool`] CURVE_ORD_RESTRICT) THEN
  ASM_REWRITE_TAC[] THEN
  W(fun (asl,w) ->
    let t = rand(lhand(rand(snd(dest_imp(snd(dest_forall(lhand w))))))) in
    ABBREV_TAC (mk_eq(`e:num`,t))) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `x0_function_field (k:A ring) N`;
    `laurent_const (k:A ring)`;
    `frob_on_places_geom_level (k:A ring) q N w`] CURVE_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`;
    `curve_uniformizer (x0_function_field (k:A ring) N)
       (frob_on_places_geom_level k q N w)`]
    X0_FUNCTION_FIELD_LAURENT_QEXPAND_MEM_RANGE_POW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x1:((1->num)->A)#((1->num)->A)->bool`
    STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `&e:int = &q * curve_ord (x0_function_field (k:A ring) N) w x1`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC
     `curve_uniformizer (x0_function_field (k:A ring) N)
        (frob_on_places_geom_level k q N w)`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[INT_MUL_RID] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`k:A ring`; `x0_function_field (k:A ring) N`;
      `laurent_const (k:A ring)`;
      `w:(((1->num)->A)#((1->num)->A)->bool)->bool`;
      `x1:((1->num)->A)#((1->num)->A)->bool`; `q:num`] CURVE_ORD_POW) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `x0_function_field (k:A ring) N`;
    `laurent_const (k:A ring)`;
    `w:(((1->num)->A)#((1->num)->A)->bool)->bool`] CURVE_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`;
    `curve_uniformizer (x0_function_field (k:A ring) N) w`]
    X0_FUNCTION_FIELD_LAURENT_QEXPAND_POW_MEM_RANGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y1:((1->num)->A)#((1->num)->A)->bool`
    STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `&q:int = &e * curve_ord (x0_function_field (k:A ring) N)
                   (frob_on_places_geom_level k q N w) y1`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `y1:((1->num)->A)#((1->num)->A)->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`k:A ring`; `x0_function_field (k:A ring) N`;
      `laurent_const (k:A ring)`;
      `w:(((1->num)->A)#((1->num)->A)->bool)->bool`;
      `curve_uniformizer (x0_function_field (k:A ring) N) w`; `q:num`]
      CURVE_ORD_POW) THEN
    ASM_REWRITE_TAC[INT_MUL_RID] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `e:num = q` SUBST_ALL_TAC THENL
   [SUBGOAL_THEN
     `&q * (curve_ord (x0_function_field (k:A ring) N) w x1 *
            curve_ord (x0_function_field k N)
              (frob_on_places_geom_level k q N w) y1) = &q * &1`
    MP_TAC THENL
     [UNDISCH_TAC
       `&e:int = &q * curve_ord (x0_function_field (k:A ring) N) w x1` THEN
      UNDISCH_TAC
       `&q:int = &e * curve_ord (x0_function_field (k:A ring) N)
                       (frob_on_places_geom_level k q N w) y1` THEN
      CONV_TAC INT_RING;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[INT_EQ_MUL_LCANCEL; INT_OF_NUM_EQ; INT_MUL_EQ_1] THEN
    STRIP_TAC THEN POP_ASSUM(K ALL_TAC) THEN
    POP_ASSUM(fun th ->
      UNDISCH_TAC
       `&e:int = &q * curve_ord (x0_function_field (k:A ring) N) w x1` THEN
      UNDISCH_TAC `~(q = 0)` THEN REWRITE_TAC[th]) THEN
    MAP_EVERY (MP_TAC o C SPEC INT_POS) [`e:num`; `q:num`] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
    is_forall(concl th) &&
    can (find_term (fun t -> t = `laurent_qexpand (k:A ring) q`)) (concl th) &&
    can (find_term (fun t -> try fst(dest_const t) = "curve_ord"
                             with Failure _ -> false)) (concl th))) THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* Here for k algebraically closed; FLT uses the algebraically closed case.  *)
(* ========================================================================= *)

let FROB_ON_PLACES_GEOM_LEVEL_SURJECTIVE = prove
 (`!(k:A ring) q N v.
     algebraically_closed_field k /\ prime q /\ ring_char k = q /\
     ~(N = 0) /\
     curve_place (k,x0_function_field k N) (laurent_const k) v
     ==> ?w. curve_place (k,x0_function_field k N) (laurent_const k) w /\
             frob_on_places_geom_level k q N w = v`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring) /\ perfect_field k` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD;
                  ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  SUBGOAL_THEN
   `field_extension (k,x0_function_field (k:A ring) N) (laurent_const k)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[X0_FUNCTION_FIELD_EXTENSION]; ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension (x0_function_field k N,x0_function_field (k:A ring) N)
                    (laurent_qexpand k q)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[X0_FUNCTION_FIELD_EXTENSION_LAURENT_QEXPAND]; ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (laurent_qexpand (k:A ring) q) (ring_carrier(x0_function_field k N)) =
    IMAGE (\x. ring_pow (x0_function_field k N) x (q EXP 1))
          (ring_carrier(x0_function_field k N))`
  ASSUME_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN
    X_GEN_TAC `z:((1->num)->A)#((1->num)->A)->bool` THEN
    REWRITE_TAC[IN_IMAGE; EXP_1] THEN EQ_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `y:((1->num)->A)#((1->num)->A)->bool`
      (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THENL
     [MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`;
        `y:((1->num)->A)#((1->num)->A)->bool`]
        X0_FUNCTION_FIELD_LAURENT_QEXPAND_MEM_RANGE_POW) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[];
      MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`;
        `y:((1->num)->A)#((1->num)->A)->bool`]
        X0_FUNCTION_FIELD_LAURENT_QEXPAND_POW_MEM_RANGE) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_extension (x0_function_field k N,x0_function_field (k:A ring) N)
                     (laurent_qexpand k q)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `x0_function_field (k:A ring) N`;
      `laurent_const (k:A ring)`; `laurent_qexpand (k:A ring) q`; `q:num`;
      `1`; `modular_jq (k:A ring)`] CURVE_FROBENIUS_TYPE_ENDO_INPUTS) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    ASM_SIMP_TAC[X0_FUNCTION_FIELD_JQ_TRANSCENDENTAL;
                 X0_FUNCTION_FIELD_FINITE_OVER_JQ;
                 X0_FUNCTION_FIELD_CURVE_OVER_PERFECT;
                 LAURENT_QEXPAND_CONST; FIELD_EXTENSION_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `x0_function_field (k:A ring) N`;
    `x0_function_field (k:A ring) N`; `laurent_const (k:A ring)`;
    `laurent_qexpand (k:A ring) q`;
    `v:(((1->num)->A)#((1->num)->A)->bool)->bool`]
    CURVE_PLACE_RESTRICT_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:(((1->num)->A)#((1->num)->A)->bool)->bool`
    STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `w:(((1->num)->A)#((1->num)->A)->bool)->bool` THEN
  ASM_REWRITE_TAC[frob_on_places_geom_level] THEN
  MP_TAC(ISPECL [`k:A ring`; `x0_function_field (k:A ring) N`;
      `laurent_qexpand k q o laurent_const (k:A ring)`;
      `laurent_const (k:A ring)`] CURVE_PLACE_CONG) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[o_THM] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC LAURENT_QEXPAND_CONST THEN ASM_REWRITE_TAC[];
    DISCH_THEN(fun th -> ASM_SMT_TAC[CONJUNCT1 th])]);;

(* ========================================================================= *)
(* With a class c of curve_pic0 and any member d of c: the value             *)
(* at c is the class of hecke_fibre_geom_level k q N d.                      *)
(* ========================================================================= *)

prioritize_real();;

the_interface := heckefibregeompic0_saved_interface;;
