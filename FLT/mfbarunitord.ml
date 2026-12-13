(* ========================================================================= *)
(* Fricke involution and cusp orders of the modular unit of prime level.     *)
(* For a field k over the rationals (h) and the unit u = Delta / Delta(q^l)  *)
(* of level l in the full function field (a hypothesis), the bar Fricke      *)
(* involution sends the coefficient image of u to l^12 / u                   *)
(* (FRICKE_INVOLUTION_BAR_COEFFEMB_MODULAR_UNIT_SERIES, l prime); the order  *)
(* of u at the cusp at infinity is 1 - l (l <> 0) and at the cusp at zero    *)
(* it is l - 1 (l prime). Here k is any field over Q. Proofs:                *)
(* is_base_change_aut_of with FRICKE_INVOLUTION_FULL_MODULAR_UNIT_SERIES;    *)
(* CUSP_INFTY_BAR_CURVE_PLACE with MODULAR_UNIT_SERIES_ORD;                  *)
(* CURVE_ORD_IMAGE, CURVE_ORD_SMUL and CURVE_ORD_INV.                        *)
(* No new definitions, overloads or infix. Numeral priority:                 *)
(* real, pinned after the needs; the interface is restored at the end.       *)
(* ========================================================================= *)

let mfbarunitord_saved_interface = !the_interface;;

type_invention_error := false;;
needs "Library/wo.ml";;
needs "Library/card.ml";;
needs "Library/permutations.ml";;
needs "Library/products.ml";;
needs "Library/floor.ml";;
needs "Library/frag.ml";;
needs "Library/prime.ml";;
needs "Library/grouptheory.ml";;
needs "Multivariate/misc.ml";;
needs "Library/iter.ml";;
needs "Multivariate/metric.ml";;
needs "Multivariate/homology.ml";;
needs "Library/matroids.ml";;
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
needs "Library/binomial.ml";;
needs "Library/pocklington.ml";;
needs "Library/ringtheory.ml";;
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
needs "100/green.ml";;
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
needs "Elliptic/ecjinv.ml";;
needs "Library/sl2z.ml";;
needs "Algebra/hopf.ml";;
prioritize_complex();;
needs "FLT/curvecomplex.ml";;
needs "FLT/curvebcreduction.ml";;
prioritize_real();;
needs "FLT/curveabelthm.ml";;
prioritize_complex();;
needs "FLT/curvefinitefield.ml";;
prioritize_num();;
needs "FLT/curvepic0finite.ml";;
needs "FLT/curvetaterank.ml";;
prioritize_complex();;
needs "FLT/modcurve_cusps.ml";;
needs "FLT/modcurve_cuspinftybar.ml";;
needs "FLT/modcurve_frickejline.ml";;
type_invention_error := false;;
needs "FLT/modcurve_phigenconj.ml";;
needs "FLT/modcurve_frickefullqexp.ml";;
needs "FLT/mf_deltadiag.ml";;
type_invention_error := false;;
needs "FLT/mf_gammah.ml";;
needs "FLT/mf_constredgauss.ml";;
needs "FLT/modcurve_unitseriesfield.ml";;
needs "FLT/modcurve_frickefullnz.ml";;
needs "FLT/modcurve_heckeswapgeom.ml";;
needs "FLT/modcurve_unitseriesfull.ml";;
type_invention_error := false;;
prioritize_real();;
prioritize_num();;
needs "FLT/polyrange.ml";;
needs "FLT/modcurve_relfinqexp.ml";;
type_invention_error := false;;
prioritize_complex();;
needs "FLT/mf_nebentypus.ml";;
needs "FLT/frickeunitseries.ml";;
needs "FLT/unitseriesresidue.ml";;
needs "FLT/modcurve_frickefullprime.ml";;

type_invention_error := true;;

prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The bar Fricke involution maps the coefficient image of the               *)
(* unit u to l^12 / u (l prime).                                             *)
(* ------------------------------------------------------------------------- *)
let FRICKE_INVOLUTION_BAR_COEFFEMB_MODULAR_UNIT_SERIES = prove
 (`!(k:B ring) (h:real->B) l.
        field k /\ ring_homomorphism(rational_field,k) h /\ prime l /\
        modular_unit_series l IN
        ring_carrier(x0_function_field_full rational_field l)
        ==> fricke_involution_bar k h l
              (laurent_coeffmap (rational_field,k) h
                (modular_unit_series l)) =
            ring_mul (laurent_field k)
             (laurent_const k (ring_pow k (ring_of_num k l) 12))
             (ring_inv (laurent_field k)
               (laurent_coeffmap (rational_field,k) h
                 (modular_unit_series l)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  REWRITE_TAC[fricke_involution_bar] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`;
                 `x0_function_field_full rational_field l`;
                 `fricke_involution_full l`]
    BASE_CHANGE_AUT_IN_GALOIS_GROUP) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[X0_FULL_SUBFIELD; FIELD_RATIONAL_FIELD;
                 X0_FULL_SUBRING_GENERATED] THEN
    REWRITE_TAC[fricke_involution_full] THEN COND_CASES_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SELECT_RULE) THEN
      REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM] THEN SMT_TAC[];
      REWRITE_TAC[RING_AUTOMORPHISM_I]];
    ALL_TAC] THEN
  REWRITE_TAC[is_base_change_aut_of] THEN
  DISCH_THEN(MP_TAC o SPEC `modular_unit_series l` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[FRICKE_INVOLUTION_FULL_MODULAR_UNIT_SERIES] THEN
  MP_TAC(SPEC `l:num` MODULAR_UNIT_SERIES_ORD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rational_field`; `k:B ring`; `h:real->B`]
    RING_HOMOMORPHISM_LAURENT_COEFFMAP) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN DISCH_TAC THEN
  SUBGOAL_THEN `field(laurent_field(rational_field))` ASSUME_TAC THENL
   [MESON_TAC[LAURENT_FIELD; FIELD_RATIONAL_FIELD]; ALL_TAC] THEN
  ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL (ASSUME
    `ring_homomorphism (laurent_field rational_field,laurent_field k)
       (laurent_coeffmap (rational_field,k) (h:real->B))`);
    MATCH_MP FIELD_HOMOMORPHISM_INV (CONJ
     (ASSUME `field(laurent_field(rational_field))`) (ASSUME
      `ring_homomorphism (laurent_field rational_field,laurent_field k)
         (laurent_coeffmap (rational_field,k) (h:real->B))`));
    LAURENT_CONST; RING_INV; FIELD_RATIONAL_FIELD;
    LAURENT_COEFFMAP_CONST; IN_RATIONAL_FIELD; RATIONAL_CLOSED] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `(&l:real) pow 12 =
    ring_pow rational_field (ring_of_num rational_field l) 12`
  SUBST1_TAC THENL [REWRITE_TAC[RATIONAL_FIELD_OPS]; ALL_TAC] THEN
  ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW
                (ASSUME `ring_homomorphism(rational_field,k) (h:real->B)`);
               RING_OF_NUM;
               MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
                (ASSUME `ring_homomorphism(rational_field,k) (h:real->B)`)]);;

(* ------------------------------------------------------------------------- *)
(* The order of u at the cusp at infinity is 1 - l.                          *)
(* ------------------------------------------------------------------------- *)
let ORD_CUSP_INFTY_BAR_COEFFEMB_MODULAR_UNIT_SERIES = prove
 (`!(k:B ring) (h:real->B) l.
        field k /\ ring_homomorphism(rational_field,k) h /\ ~(l = 0) /\
        modular_unit_series l IN
        ring_carrier(x0_function_field_full rational_field l)
        ==> curve_ord (modular_function_field_bar k h l)
                      (cusp_infty_bar k h l)
              (laurent_coeffmap (rational_field,k) h
                (modular_unit_series l)) =
            &1 - &l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `l:num` MODULAR_UNIT_SERIES_ORD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `laurent_coeffmap (rational_field,k) (h:real->B)
      (modular_unit_series l) IN
    ring_carrier(modular_function_field_bar k h l)`
  ASSUME_TAC THENL
   [REWRITE_TAC[modular_function_field_bar; laurent_base_change] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
    ASM_SIMP_TAC[LAURENT_COEFFMAP; IN_UNION; FIELD_RATIONAL_FIELD] THEN
    DISJ2_TAC THEN MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(laurent_coeffmap (rational_field,k) (h:real->B)
        (modular_unit_series l) = ring_0(laurent_field k))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `k:B ring`; `h:real->B`]
      LAURENT_COEFFMAP_INJECTIVE) THEN
    MP_TAC(ISPECL [`rational_field`; `k:B ring`; `h:real->B`]
      RING_HOMOMORPHISM_LAURENT_COEFFMAP) THEN
    ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
    ASM_MESON_TAC[RING_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `l:num`]
    CUSP_INFTY_BAR_CURVE_PLACE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC
    `laurent_coeffmap (rational_field,k) (h:real->B)
       (modular_unit_series l)` o CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[LAURENT_ORD_COEFFMAP; FIELD_RATIONAL_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The order of u at the cusp at zero is l - 1 (l prime).                    *)
(* ------------------------------------------------------------------------- *)
let ORD_CUSP_ZERO_BAR_COEFFEMB_MODULAR_UNIT_SERIES = prove
 (`!(k:B ring) (h:real->B) l.
        field k /\ ring_homomorphism(rational_field,k) h /\ prime l /\
        modular_unit_series l IN
        ring_carrier(x0_function_field_full rational_field l)
        ==> curve_ord (modular_function_field_bar k h l)
                      (cusp_zero_bar k h l)
              (laurent_coeffmap (rational_field,k) h
                (modular_unit_series l)) =
            &l - &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  MP_TAC(SPEC `l:num` MODULAR_UNIT_SERIES_ORD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `laurent_coeffmap (rational_field,k) (h:real->B)
      (modular_unit_series l) IN
    ring_carrier(modular_function_field_bar k h l)`
  ASSUME_TAC THENL
   [REWRITE_TAC[modular_function_field_bar; laurent_base_change] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
    ASM_SIMP_TAC[LAURENT_COEFFMAP; IN_UNION; FIELD_RATIONAL_FIELD] THEN
    DISJ2_TAC THEN MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(laurent_coeffmap (rational_field,k) (h:real->B)
        (modular_unit_series l) = ring_0(laurent_field k))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `k:B ring`; `h:real->B`]
      LAURENT_COEFFMAP_INJECTIVE) THEN
    MP_TAC(ISPECL [`rational_field`; `k:B ring`; `h:real->B`]
      RING_HOMOMORPHISM_LAURENT_COEFFMAP) THEN
    ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
    ASM_MESON_TAC[RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_automorphism (modular_function_field_bar k h l)
                      (fricke_involution_bar (k:B ring) h l)`
  ASSUME_TAC THENL
   [REWRITE_TAC[fricke_involution_bar; modular_function_field_bar] THEN
    MP_TAC(ISPECL [`k:B ring`; `h:real->B`;
                   `x0_function_field_full rational_field l`;
                   `fricke_involution_full l`]
      BASE_CHANGE_AUT_IN_GALOIS_GROUP) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[X0_FULL_SUBFIELD; FIELD_RATIONAL_FIELD;
                   X0_FULL_SUBRING_GENERATED] THEN
      REWRITE_TAC[fricke_involution_full] THEN COND_CASES_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o SELECT_RULE) THEN
        REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM] THEN SMT_TAC[];
        REWRITE_TAC[RING_AUTOMORPHISM_I]];
      REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM] THEN MESON_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `l:num`]
    CUSP_INFTY_BAR_CURVE_PLACE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[cusp_zero_bar] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `l:num`;
                 `laurent_coeffmap (rational_field,k) (h:real->B)
                    (modular_unit_series l)`]
    FRICKE_INVOLUTION_BAR_APPLY_APPLY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
  MP_TAC(ISPECL [`k:B ring`; `modular_function_field_bar (k:B ring) h l`;
                 `laurent_const (k:B ring)`;
                 `fricke_involution_bar (k:B ring) h l`;
                 `cusp_infty_bar (k:B ring) h l`;
                 `fricke_involution_bar (k:B ring) h l
                   (laurent_coeffmap (rational_field,k) (h:real->B)
                    (modular_unit_series l))`]
    CURVE_ORD_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[RING_AUTOMORPHISM_IMP_ENDOMORPHISM; ring_endomorphism;
                  RING_HOMOMORPHISM_IN_CARRIER];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[FRICKE_INVOLUTION_BAR_COEFFEMB_MODULAR_UNIT_SERIES] THEN
  SUBGOAL_THEN `field(modular_function_field_bar (k:B ring) h l)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[MODULAR_FUNCTION_FIELD_BAR_EXTENSION; field_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv (modular_function_field_bar (k:B ring) h l)
      (laurent_coeffmap (rational_field,k) (h:real->B)
                    (modular_unit_series l)) =
    ring_inv (laurent_field k)
      (laurent_coeffmap (rational_field,k) (h:real->B)
                    (modular_unit_series l))`
  ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`field(modular_function_field_bar (k:B ring) h l)`;
      `laurent_coeffmap (rational_field,k) (h:real->B)
                    (modular_unit_series l) IN
       ring_carrier(modular_function_field_bar (k:B ring) h l)`] THEN
    REWRITE_TAC[modular_function_field_bar; laurent_base_change] THEN
    REPEAT DISCH_TAC THEN MATCH_MP_TAC RING_INV_SUBFIELD_GENERATED THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (modular_function_field_bar (k:B ring) h l) =
    ring_mul (laurent_field k)`
  ASSUME_TAC THENL
   [REWRITE_TAC[modular_function_field_bar; laurent_base_change;
                SUBFIELD_GENERATED];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM(ASSUME
   `ring_mul (modular_function_field_bar (k:B ring) h l) =
    ring_mul (laurent_field k)`)] THEN
  REWRITE_TAC[GSYM(ASSUME
   `ring_inv (modular_function_field_bar (k:B ring) h l)
      (laurent_coeffmap (rational_field,k) (h:real->B)
                    (modular_unit_series l)) =
    ring_inv (laurent_field k)
      (laurent_coeffmap (rational_field,k) (h:real->B)
                    (modular_unit_series l))`)] THEN
  MP_TAC(ISPECL [`k:B ring`; `modular_function_field_bar (k:B ring) h l`;
                 `laurent_const (k:B ring)`; `cusp_infty_bar (k:B ring) h l`;
                 `ring_pow k (ring_of_num k l) 12:B`;
                 `ring_inv (modular_function_field_bar (k:B ring) h l)
                    (laurent_coeffmap (rational_field,k) (h:real->B)
                    (modular_unit_series l))`]
    CURVE_ORD_SMUL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MODULAR_FUNCTION_FIELD_BAR_EXTENSION; RING_INV; RING_POW;
                 RING_OF_NUM; FIELD_POW_EQ_0; ARITH_EQ] THEN
    SUBGOAL_THEN `ring_char (k:B ring) = 0` MP_TAC THENL
     [MP_TAC(ISPECL [`h:real->B`; `rational_field`; `k:B ring`]
        PRIME_SUBFIELD_TOWER_LAW) THEN
      ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN
      DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
      REWRITE_TAC[RING_CHAR_EQ_0; RATIONAL_FIELD_OPS; REAL_OF_NUM_EQ;
                  RATIONAL_FIELD_CLAUSES];
      ALL_TAC] THEN
    REWRITE_TAC[RING_CHAR_EQ_0] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `modular_function_field_bar (k:B ring) h l`;
                 `laurent_const (k:B ring)`; `cusp_infty_bar (k:B ring) h l`;
                 `laurent_coeffmap (rational_field,k) (h:real->B)
                    (modular_unit_series l)`]
    CURVE_ORD_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `l:num`]
    ORD_CUSP_INFTY_BAR_COEFFEMB_MODULAR_UNIT_SERIES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC);;

the_interface := mfbarunitord_saved_interface;;
