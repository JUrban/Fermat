(* ========================================================================= *)
(* The cusp at infinity of the function field of X_0(N) over an              *)
(* algebraically closed field, the degree of a divisor off the cusp, and the *)
(* push-forward of a divisor along a bijection of places; the cusp at zero   *)
(* and the orders of the q-expansions of j at both cusps, which differ for N *)
(* > 1.                                                                      *)
(*                                                                           *)
(* As in FLT/modcurve_ffbar.ml: the function field of X_0(N) is              *)
(* modular_function_field_bar l h n for a field l with a ring homomorphism h *)
(* from Q; a place is a set w with curve_place; the divisor c [v] is         *)
(* frag_cmul c (frag_of v); the class of D is the right coset of CURVE_PIC0; *)
(* the push-forward of D along e is frag_extend (\v. frag_of (e v)) D. The   *)
(* place cusp_infty_bar is the q-adic place of LAURENT_QADIC_PLACE           *)
(* (FLT/modcurve_cusps.ml); cusp_zero_bar is its image under the Fricke      *)
(* involution. New definitions: cusp_infty_bar, off_base_mass and            *)
(* cusp_zero_bar.                                                            *)
(* ========================================================================= *)
(* Pruned for this repository: 9 of the 12 theorems of this file are kept.   *)

type_invention_error := false;;
needs "FLT/curveabelthm.ml";;
needs "100/perfect.ml";;
needs "FLT/curvepic0finite.ml";;
needs "FLT/curvetaterank.ml";;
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
needs "Library/finite_fields.ml";;
needs "ANT/decomposition.ml";;
needs "ANT/relative_degree.ml";;
needs "ANT/nf_valuation.ml";;
needs "ANT/integrality.ml";;
needs "ANT/dedekind_kummer.ml";;
needs "Library/integer.ml";;
needs "Library/multiplicative.ml";;
needs "Library/primitive.ml";;
needs "EC/misc.ml";;
needs "EC/weierstrass.ml";;
needs "Library/floor.ml";;
needs "ANT/ufd.ml";;
needs "ANT/integral_primes.ml";;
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
needs "FLT/curvedivisor.ml";;
needs "FLT/curveplace.ml";;
needs "FLT/curvelspace.ml";;
needs "FLT/curvepushpull.ml";;
needs "FLT/modcurve_cusps.ml";;
needs "FLT/jzerohecke.ml";;
needs "FLT/modcurve_ffbarrr_state.ml";;
type_invention_error := true;;

let modcurve_cuspinftybar_saved_interface = !the_interface;;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The cusp at infinity.                                                     *)
(* ------------------------------------------------------------------------- *)

(* The place of the function field of X_0(N) at the q-expansion of j, whose  *)
(* valuation ring is the set of elements that are 0 or of q-adic order >= 0. *)
let cusp_infty_bar = new_definition
 `cusp_infty_bar (l:B ring) (h:real->B) (n:num) =
        {x | x IN ring_carrier(modular_function_field_bar l h n) /\
             (x = ring_0(laurent_field l) \/ &0 <= laurent_ord l x)}`;;

(* CUSP_INFTY_BAR_CURVE_PLACE: cusp_infty_bar is a place of degree 1         *)
(* whose valuation is the q-adic order (LAURENT_QADIC_PLACE and              *)
(* LAURENT_QADIC_PLACE_DEGREE; j = modular_jq l has order -1).               *)
let CUSP_INFTY_BAR_CURVE_PLACE = prove
 (`!(l:B ring) (h:real->B) n.
     field l /\ ring_homomorphism(rational_field,l) h
     ==> curve_place (l,modular_function_field_bar l h n) (laurent_const l)
                     (cusp_infty_bar l h n) /\
         curve_place_degree (l,modular_function_field_bar l h n)
                            (laurent_const l) (cusp_infty_bar l h n) = 1 /\
         !f. f IN ring_carrier(modular_function_field_bar l h n) /\
             ~(f = ring_0(laurent_field l))
             ==> curve_ord (modular_function_field_bar l h n)
                           (cusp_infty_bar l h n) f = laurent_ord l f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `s = IMAGE (laurent_const l) (ring_carrier l) UNION
        IMAGE (laurent_coeffmap (rational_field,l) (h:real->B))
              (ring_carrier(x0_function_field_full rational_field n))` THEN
  SUBGOAL_THEN
   `modular_function_field_bar (l:B ring) h n =
    subfield_generated (laurent_field l) s`
  ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN
    REWRITE_TAC[modular_function_field_bar; laurent_base_change];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (laurent_const l) (ring_carrier l) SUBSET s /\
    s SUBSET ring_carrier(laurent_field (l:B ring))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN REWRITE_TAC[SUBSET_UNION; UNION_SUBSET] THEN
    ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; LAURENT_CONST] THEN
    X_GEN_TAC `z:((1->num)->real)#((1->num)->real)->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`rational_field`; `l:B ring`; `h:real->B`;
                   `z:((1->num)->real)#((1->num)->real)->bool`]
      LAURENT_COEFFMAP) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN
    UNDISCH_TAC
     `z IN ring_carrier(x0_function_field_full rational_field n)` THEN
    REWRITE_TAC[x0_function_field_full] THEN
    MP_TAC(ISPECL [`laurent_field rational_field`;
      `IMAGE (laurent_const rational_field) (ring_carrier rational_field) UNION
       {x | ?d. ~(d = 0) /\ d divides n /\
                x = laurent_qexpand rational_field d
                     (modular_jq rational_field)}`]
      RING_CARRIER_SUBFIELD_GENERATED_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_jq (l:B ring) IN ring_carrier(modular_function_field_bar l h n)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "s" THEN
    REWRITE_TAC[IN_UNION] THEN DISJ2_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `modular_jq rational_field` THEN
    ASM_SIMP_TAC[MODULAR_JQ_COEFFEMB; X0_FULL_MODULAR_JQ;
                 FIELD_RATIONAL_FIELD];
    ALL_TAC] THEN
  REWRITE_TAC[cusp_infty_bar] THEN
  MP_TAC(ISPECL [`l:B ring`; `modular_function_field_bar (l:B ring) h n`;
                 `s:(((1->num)->B)#((1->num)->B)->bool)->bool`;
                 `modular_jq (l:B ring)`] LAURENT_QADIC_PLACE) THEN
  MP_TAC(ISPECL [`l:B ring`; `modular_function_field_bar (l:B ring) h n`;
                 `s:(((1->num)->B)#((1->num)->B)->bool)->bool`;
                 `modular_jq (l:B ring)`] LAURENT_QADIC_PLACE_DEGREE) THEN
  ASM_SIMP_TAC[LAURENT_ORD_MODULAR_JQ]);;

(* ------------------------------------------------------------------------- *)
(* The cusp at zero and the orders of q-expansions of j at the cusps.        *)
(* ------------------------------------------------------------------------- *)

(* LAURENT_QEXPAND_EQ_ZERO: a q-expansion is 0 only for 0.                   *)
let LAURENT_QEXPAND_EQ_ZERO = prove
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

(* The order at the cusp at infinity of the coefficient image of j(q^d) is   *)
(* -d (d | N, d <> 0); here N = 0 too.                                       *)
(* Proof: CUSP_INFTY_BAR_CURVE_PLACE, LAURENT_ORD_QEXPAND                    *)
(* and LAURENT_ORD_MODULAR_JQ.                                               *)
let ORD_CUSP_INFTY_BAR_COEFFEMB_QEXPAND = prove
 (`!(l:B ring) (h:real->B) n d.
     field l /\ ring_homomorphism(rational_field,l) h /\
     ~(d = 0) /\ d divides n
     ==> curve_ord (modular_function_field_bar l h n) (cusp_infty_bar l h n)
           (laurent_coeffmap (rational_field,l) h
             (laurent_qexpand rational_field d (modular_jq rational_field))) =
         --(&d)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `laurent_coeffmap (rational_field,l) (h:real->B)
      (laurent_qexpand rational_field d (modular_jq rational_field)) IN
    ring_carrier(modular_function_field_bar l h n)`
  ASSUME_TAC THENL
   [REWRITE_TAC[modular_function_field_bar; laurent_base_change] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
    ASM_SIMP_TAC[LAURENT_COEFFMAP; LAURENT_QEXPAND; MODULAR_JQ; IN_UNION;
                 FIELD_RATIONAL_FIELD] THEN
    DISJ2_TAC THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
    MATCH_MP_TAC X0_FULL_QEXPAND_MODULAR_JQ THEN
    ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `h:real->B`; `n:num`]
    CUSP_INFTY_BAR_CURVE_PLACE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC
    `laurent_coeffmap (rational_field,l) (h:real->B)
       (laurent_qexpand rational_field d (modular_jq rational_field))` o
    CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[MODULAR_JQ_COEFFMAP_QEXPAND; FIELD_RATIONAL_FIELD] THEN
  ASM_SIMP_TAC[LAURENT_QEXPAND_EQ_ZERO; MODULAR_JQ; LAURENT_ORD_MODULAR_JQ;
               LAURENT_ORD_QEXPAND] THEN
  DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC);;

(* The image of the cusp at infinity under the Fricke involution of the      *)
(* function field of X_0(N).                                                 *)
let cusp_zero_bar = new_definition
 `cusp_zero_bar (l:B ring) (h:real->B) (n:num) =
        IMAGE (fricke_involution_bar l h n) (cusp_infty_bar l h n)`;;

(* The order at the cusp at zero of the coefficient image of j(q^b) is -a    *)
(* (the Fricke involution is an automorphism of the full function field, a * *)
(* b = N). Proof: the Fricke involution                                      *)
(* maps j(q^a) to j(q^b) (FRICKE_INVOLUTION_BAR_COEFFMAP_QEXPAND),           *)
(* CURVE_ORD_IMAGE and ORD_CUSP_INFTY_BAR_COEFFEMB_QEXPAND.                  *)
let ORD_CUSP_ZERO_BAR_COEFFEMB_QEXPAND = prove
 (`!(l:B ring) (h:real->B) n a b.
     field l /\ ring_homomorphism(rational_field,l) h /\ ~(n = 0) /\
     is_fricke_aut_full n (fricke_involution_full n) /\ a * b = n
     ==> curve_ord (modular_function_field_bar l h n) (cusp_zero_bar l h n)
           (laurent_coeffmap (rational_field,l) h
             (laurent_qexpand rational_field b (modular_jq rational_field))) =
         --(&a)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~((a:num) = 0) /\ ~((b:num) = 0)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[MULT_CLAUSES]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `h:real->B`; `n:num`; `a:num`; `b:num`]
    FRICKE_INVOLUTION_BAR_COEFFMAP_QEXPAND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `ring_automorphism (modular_function_field_bar l h n)
                      (fricke_involution_bar (l:B ring) h n)`
  ASSUME_TAC THENL
   [REWRITE_TAC[fricke_involution_bar; modular_function_field_bar] THEN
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
      REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM] THEN MESON_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `h:real->B`; `n:num`]
    CUSP_INFTY_BAR_CURVE_PLACE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(a:num) divides n` ASSUME_TAC THENL
   [UNDISCH_TAC `(a:num) * b = n` THEN CONV_TAC NUMBER_RULE; ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_coeffmap (rational_field,l) (h:real->B)
      (laurent_qexpand rational_field a (modular_jq rational_field)) IN
    ring_carrier(modular_function_field_bar l h n)`
  ASSUME_TAC THENL
   [REWRITE_TAC[modular_function_field_bar; laurent_base_change] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
    ASM_SIMP_TAC[LAURENT_COEFFMAP; LAURENT_QEXPAND; MODULAR_JQ; IN_UNION;
                 FIELD_RATIONAL_FIELD] THEN
    DISJ2_TAC THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
    MATCH_MP_TAC X0_FULL_QEXPAND_MODULAR_JQ THEN
    ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD];
    ALL_TAC] THEN
  REWRITE_TAC[cusp_zero_bar] THEN
  MP_TAC(ISPECL [`l:B ring`; `modular_function_field_bar (l:B ring) h n`;
                 `laurent_const (l:B ring)`;
                 `fricke_involution_bar (l:B ring) h n`;
                 `cusp_infty_bar (l:B ring) h n`;
                 `laurent_coeffmap (rational_field,l) (h:real->B)
                   (laurent_qexpand rational_field a
                     (modular_jq rational_field))`]
    CURVE_ORD_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC ORD_CUSP_INFTY_BAR_COEFFEMB_QEXPAND THEN
  ASM_REWRITE_TAC[]);;

(* The order at the cusp at zero of the                                      *)
(* coefficient image of j is -N (a = N, b = 1 above; LAURENT_QEXPAND_1).     *)
let ORD_CUSP_ZERO_BAR_COEFFEMB_JQ = prove
 (`!(l:B ring) (h:real->B) n.
     field l /\ ring_homomorphism(rational_field,l) h /\ ~(n = 0) /\
     is_fricke_aut_full n (fricke_involution_full n)
     ==> curve_ord (modular_function_field_bar l h n) (cusp_zero_bar l h n)
           (laurent_coeffmap (rational_field,l) h
             (modular_jq rational_field)) =
         --(&n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `h:real->B`; `n:num`; `n:num`; `1:num`]
    ORD_CUSP_ZERO_BAR_COEFFEMB_QEXPAND) THEN
  ASM_SIMP_TAC[MULT_CLAUSES; LAURENT_QEXPAND_1; MODULAR_JQ;
               FIELD_RATIONAL_FIELD]);;

(* The order at the cusp at zero of the                                      *)
(* coefficient image of j(q^N) is -1 (a = 1, b = N above).                   *)
let ORD_CUSP_ZERO_BAR_COEFFEMB_JQN = prove
 (`!(l:B ring) (h:real->B) n.
     field l /\ ring_homomorphism(rational_field,l) h /\ ~(n = 0) /\
     is_fricke_aut_full n (fricke_involution_full n)
     ==> curve_ord (modular_function_field_bar l h n) (cusp_zero_bar l h n)
           (laurent_coeffmap (rational_field,l) h
             (laurent_qexpand rational_field n
               (modular_jq rational_field))) =
         --(&1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `h:real->B`; `n:num`; `1:num`; `n:num`]
    ORD_CUSP_ZERO_BAR_COEFFEMB_QEXPAND) THEN
  ASM_SIMP_TAC[MULT_CLAUSES]);;

(* CUSP_ZERO_BAR_CURVE_PLACE: cusp_zero_bar is a place (the image of         *)
(* the place cusp_infty_bar under the Fricke involution, an element of       *)
(* the Galois group over the constants; CURVE_PLACE_IMAGE).                  *)
let CUSP_ZERO_BAR_CURVE_PLACE = prove
 (`!(l:B ring) (h:real->B) n.
     field l /\ ring_homomorphism(rational_field,l) h
     ==> curve_place (l,modular_function_field_bar l h n) (laurent_const l)
                     (cusp_zero_bar l h n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `fricke_involution_bar (l:B ring) h n IN
    group_carrier(galois_group (l,modular_function_field_bar l h n)
                               (laurent_const l))`
  MP_TAC THENL
   [REWRITE_TAC[fricke_involution_bar; modular_function_field_bar] THEN
    MP_TAC(ISPECL [`l:B ring`; `h:real->B`;
                   `x0_function_field_full rational_field n`;
                   `fricke_involution_full n`]
      BASE_CHANGE_AUT_IN_GALOIS_GROUP) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[X0_FULL_SUBFIELD; FIELD_RATIONAL_FIELD;
                   X0_FULL_SUBRING_GENERATED] THEN
      REWRITE_TAC[fricke_involution_full] THEN COND_CASES_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o SELECT_RULE) THEN
        REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM] THEN MESON_TAC[];
        REWRITE_TAC[RING_AUTOMORPHISM_I]];
      SIMP_TAC[]];
    REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM] THEN STRIP_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `h:real->B`; `n:num`]
    CUSP_INFTY_BAR_CURVE_PLACE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[cusp_zero_bar] THEN MATCH_MP_TAC CURVE_PLACE_IMAGE THEN
  EXISTS_TAC `I:B->B` THEN
  ASM_SIMP_TAC[RING_AUTOMORPHISM_I; I_THM]);;

(* j is a cusp at the cusp at zero, i.e. it                                  *)
(* lies outside the valuation ring there (its order is -N < 0 by             *)
(* ORD_CUSP_ZERO_BAR_COEFFEMB_JQ; CURVE_PLACE_NOT_MEM_ORD).                  *)
let IS_CUSP_CUSP_ZERO_BAR = prove
 (`!(l:B ring) (h:real->B) n.
     field l /\ ring_homomorphism(rational_field,l) h /\ ~(n = 0) /\
     is_fricke_aut_full n (fricke_involution_full n)
     ==> ~(laurent_coeffmap (rational_field,l) h (modular_jq rational_field) IN
           cusp_zero_bar l h n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `h:real->B`; `n:num`]
    CUSP_ZERO_BAR_CURVE_PLACE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `laurent_coeffmap (rational_field,l) (h:real->B)
      (modular_jq rational_field) IN
    ring_carrier(modular_function_field_bar l h n)`
  ASSUME_TAC THENL
   [REWRITE_TAC[modular_function_field_bar; laurent_base_change] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
    ASM_SIMP_TAC[LAURENT_COEFFMAP; MODULAR_JQ; IN_UNION;
                 FIELD_RATIONAL_FIELD] THEN
    DISJ2_TAC THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
    MATCH_MP_TAC X0_FULL_MODULAR_JQ THEN
    REWRITE_TAC[FIELD_RATIONAL_FIELD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `modular_function_field_bar (l:B ring) h n`;
                 `laurent_const (l:B ring)`; `cusp_zero_bar (l:B ring) h n`;
                 `laurent_coeffmap (rational_field,l) (h:real->B)
                    (modular_jq rational_field)`]
    CURVE_PLACE_NOT_MEM_ORD) THEN
  ASM_SIMP_TAC[ORD_CUSP_ZERO_BAR_COEFFEMB_JQ] THEN
  ASM_REWRITE_TAC[INT_NEG_LT0; INT_OF_NUM_LT; LT_NZ]);;

(* For N > 1 the cusps at zero and at                                        *)
(* infinity differ (j has order -N at the first and -1 at the second,        *)
(* ORD_CUSP_INFTY_BAR_COEFFEMB_QEXPAND with d = 1).                          *)
let CUSP_ZERO_BAR_NE_CUSP_INFTY_BAR = prove
 (`!(l:B ring) (h:real->B) n.
     field l /\ ring_homomorphism(rational_field,l) h /\ ~(n = 0) /\
     is_fricke_aut_full n (fricke_involution_full n) /\ 1 < n
     ==> ~(cusp_zero_bar l h n = cusp_infty_bar l h n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `1 divides (n:num)` ASSUME_TAC THENL
   [CONV_TAC NUMBER_RULE; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `h:real->B`; `n:num`]
    ORD_CUSP_ZERO_BAR_COEFFEMB_JQ) THEN
  MP_TAC(ISPECL [`l:B ring`; `h:real->B`; `n:num`; `1:num`]
    ORD_CUSP_INFTY_BAR_COEFFEMB_QEXPAND) THEN
  ASM_SIMP_TAC[LAURENT_QEXPAND_1; MODULAR_JQ; FIELD_RATIONAL_FIELD;
               ARITH_EQ] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[INT_EQ_NEG2; INT_OF_NUM_EQ] THEN
  UNDISCH_TAC `1 < n` THEN ARITH_TAC);;

the_interface := modcurve_cuspinftybar_saved_interface;;
