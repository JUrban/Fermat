(* ========================================================================== *)
(* FLT/modcurve_unitseriesord.ml: the modular unit series Delta(q) /         *)
(* Delta(q^d) and its inverse are integral over Q[j] for every               *)
(* d <> 0, and their images have order 0 at every place of the modular       *)
(* function field over a field k0 at which j is integral, i.e. at every      *)
(* non-cusp.                                                                 *)
(* Priority: num, pinned after the needs; prioritize_real at the end and     *)
(* the interface restored as the last line.                                   *)
(* ========================================================================== *)
(* Pruned for this repository: 6 of the 7 theorems of this file are kept.    *)

let modcurve_unitseriesord_saved_interface = !the_interface;;

type_invention_error := false;;
needs "Library/wo.ml";;
needs "Library/card.ml";;
needs "Library/matroids.ml";;
needs "Library/binomial.ml";;
needs "Library/iter.ml";;
needs "Library/prime.ml";;
needs "Library/pocklington.ml";;
needs "Library/ringtheory.ml";;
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
needs "FLT/modcurve_laurent.ml";;
needs "FLT/modcurve_jq.ml";;
prioritize_complex();;
needs "FLT/modcurve_phi.ml";;
needs "FLT/modcurve_x0.ml";;
needs "FLT/jzerohecke.ml";;
needs "FLT/modcurve_fibremodel.ml";;
needs "FLT/modcurve_mazurff.ml";;
needs "FLT/curveplace.ml";;
needs "FLT/curveprincipal.ml";;
type_invention_error := false;;
needs "FLT/curvealgcompositum.ml";;
needs "FLT/modcurve_unitseriesfield.ml";;
needs "FLT/modcurve_unitseriesfull.ml";;
needs "FLT/modcurve_unitseriesjq.ml";;
type_invention_error := true;;

prioritize_num();;

(* -------------------------------------------------------------------------- *)
(* Integrality over k[j] (the subring generated by j and the constants)       *)
(* transfers along the coefficient map of a ring homomorphism k -> l.         *)
(* -------------------------------------------------------------------------- *)
let INTEGRAL_ADJOIN_JQ_LAURENT_COEFFMAP = prove
 (`!(k:A ring) (l:B ring) (h:A->B) x.
     field k /\ field l /\ ring_homomorphism(k,l) h /\
     integral_element
      (subring_generated (laurent_field k)
        (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k)),
       laurent_field k) I x
     ==> integral_element
          (subring_generated (laurent_field l)
            (modular_jq l INSERT IMAGE (laurent_const l) (ring_carrier l)),
           laurent_field l) I (laurent_coeffmap (k,l) h x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `laurent_field (k:A ring)`;
    `laurent_field (l:B ring)`; `laurent_const (k:A ring)`;
    `\c:A. laurent_const (l:B ring) ((h:A->B) c)`;
    `laurent_coeffmap (k:A ring,l:B ring) h`; `modular_jq (k:A ring)`;
    `x:((1->num)->A)#((1->num)->A)->bool`] INTEGRAL_ELEMENT_ADJOIN_IMAGE) THEN
  ASM_SIMP_TAC[LAURENT_CONST; RING_HOMOMORPHISM_LAURENT_COEFFMAP; MODULAR_JQ;
               LAURENT_COEFFMAP_CONST; MODULAR_JQ_COEFFMAP] THEN
  DISCH_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`subring_generated (laurent_field (l:B ring))
      (modular_jq l INSERT
       IMAGE (\c:A. laurent_const l ((h:A->B) c)) (ring_carrier k))`;
    `laurent_field (l:B ring)`;
    `I:(((1->num)->B)#((1->num)->B)->bool)->
       (((1->num)->B)#((1->num)->B)->bool)`;
    `modular_jq (l:B ring) INSERT IMAGE (laurent_const l) (ring_carrier l)`;
    `laurent_coeffmap (k:A ring,l:B ring) h x`]
   INTEGRAL_ELEMENT_OVER_SUBRING) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_FROM_SUBRING_GENERATED; RING_HOMOMORPHISM_I;
               IMAGE_I] THEN
  MATCH_MP_TAC SUBRING_GENERATED_MONO THEN
  REWRITE_TAC[SUBSET; IN_INSERT; IN_IMAGE] THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]);;

(* -------------------------------------------------------------------------- *)
(* laurent_qexpand n keeps integrality over k[j]: the image is integral over  *)
(* k[j(q^n)], and j(q^n) is integral over k[j]                                *)
(* (MODULAR_POLYNOMIAL_DATA_INTEGRAL_JQN_MUL). The local adjtrans is a copy   *)
(* of INTEGRAL_ELEMENT_ADJOIN_TRANS (FLT/lambdanminpoly.ml).                  *)
(* -------------------------------------------------------------------------- *)
let INTEGRAL_ADJOIN_JQ_LAURENT_QEXPAND =
  let adjtrans = prove
   (`!(l:A ring) s y x.
           s SUBSET ring_carrier l /\
           integral_element (subring_generated l s,l) I y /\
           integral_element (subring_generated l (y INSERT s),l) I x
           ==> integral_element (subring_generated l s,l) I x`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(y:A) IN ring_carrier l` ASSUME_TAC THENL
     [ASM_MESON_TAC[integral_element]; ALL_TAC] THEN
    SUBGOAL_THEN `!t. ring_homomorphism(subring_generated l t,l) (I:A->A)`
    ASSUME_TAC THENL
     [REWRITE_TAC[I_DEF; RING_HOMOMORPHISM_INCLUSION]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_carrier(subring_generated l (y INSERT s)) SUBSET
      {z | integral_element (subring_generated l s,l) (I:A->A) z}`
    ASSUME_TAC THENL
     [MATCH_MP_TAC SUBRING_GENERATED_MINIMAL THEN
      ASM_SIMP_TAC[INTEGRAL_CLOSURE_SUBRING] THEN
      REWRITE_TAC[SUBSET; IN_INSERT; IN_ELIM_THM] THEN
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`subring_generated l s:A ring`; `l:A ring`; `I:A->A`;
                     `x':A`] INTEGRAL_ELEMENT_IMAGE) THEN
      ASM_SIMP_TAC[I_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC SUBRING_GENERATED_INC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(I:A->A) = I o I` SUBST1_TAC THENL
     [REWRITE_TAC[I_O_ID]; ALL_TAC] THEN
    MATCH_MP_TAC INTEGRAL_ELEMENT_TRANS THEN
    EXISTS_TAC `subring_generated l (y INSERT s):A ring` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [SUBGOAL_THEN
       `subring_generated l s =
        subring_generated (subring_generated l (y INSERT s)) (s:A->bool)`
      SUBST1_TAC THENL
       [CONV_TAC SYM_CONV THEN MATCH_MP_TAC SUBRING_GENERATED_IDEMPOT THEN
        SET_TAC[];
        REWRITE_TAC[I_DEF; RING_HOMOMORPHISM_INCLUSION]];
      ALL_TAC] THEN
    X_GEN_TAC `z:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`subring_generated l s:A ring`; `l:A ring`; `I:A->A`;
                   `ring_carrier(subring_generated l (y INSERT s)):A->bool`;
                   `z:A`] INTEGRAL_ELEMENT_SUBRING_GENERATED) THEN
    ASM_REWRITE_TAC[SUBRING_GENERATED_BY_SUBRING_GENERATED;
                    SUBRING_SUBRING_GENERATED; IMAGE_I] THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC SUBRING_GENERATED_MONO THEN SET_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    ASM SET_TAC[]) in
  prove
 (`!(k:A ring) n x.
     field k /\ ~(n = 0) /\
     integral_element
      (subring_generated (laurent_field k)
        (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k)),
       laurent_field k) I x
     ==> integral_element
          (subring_generated (laurent_field k)
            (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k)),
           laurent_field k) I (laurent_qexpand k n x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_FIELD) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k) SUBSET
    ring_carrier(laurent_field (k:A ring))`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_INSERT; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[LAURENT_CONST; MODULAR_JQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `integral_element
     (subring_generated (laurent_field (k:A ring))
        (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k)),
      laurent_field k) I (laurent_qexpand k n (modular_jq k))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(X_CHOOSE_THEN `c:num->num->int`
     (X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) o
     MATCH_MP MODULAR_POLYNOMIAL_DATA_NONEMPTY) THEN
    MP_TAC(ISPECL [`k:A ring`;
      `modular_jq (k:A ring) INSERT IMAGE (laurent_const k) (ring_carrier k)`;
      `n:num`; `c:num->num->int`; `m:num`; `1`]
      MODULAR_POLYNOMIAL_DATA_INTEGRAL_JQN_MUL) THEN
    ASM_REWRITE_TAC[MULT_CLAUSES; ARITH_EQ] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[LAURENT_QEXPAND_1; MODULAR_JQ; IN_INSERT; INSERT_SUBSET];
    ALL_TAC] THEN
  MATCH_MP_TAC adjtrans THEN
  EXISTS_TAC `laurent_qexpand k n (modular_jq (k:A ring))` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `laurent_field (k:A ring)`;
    `laurent_field (k:A ring)`; `laurent_const (k:A ring)`;
    `laurent_const (k:A ring)`; `laurent_qexpand (k:A ring) n`;
    `modular_jq (k:A ring)`; `x:((1->num)->A)#((1->num)->A)->bool`]
    INTEGRAL_ELEMENT_ADJOIN_IMAGE) THEN
  ASM_SIMP_TAC[LAURENT_CONST; RING_HOMOMORPHISM_LAURENT_QEXPAND; MODULAR_JQ;
               LAURENT_QEXPAND_CONST] THEN
  DISCH_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`subring_generated (laurent_field (k:A ring))
      (laurent_qexpand k n (modular_jq k) INSERT
       IMAGE (laurent_const k) (ring_carrier k))`;
    `laurent_field (k:A ring)`;
    `I:(((1->num)->A)#((1->num)->A)->bool)->
       (((1->num)->A)#((1->num)->A)->bool)`;
    `laurent_qexpand k n (modular_jq k) INSERT modular_jq k INSERT
     IMAGE (laurent_const k) (ring_carrier (k:A ring))`;
    `laurent_qexpand (k:A ring) n x`]
   INTEGRAL_ELEMENT_OVER_SUBRING) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_FROM_SUBRING_GENERATED; RING_HOMOMORPHISM_I;
               IMAGE_I] THEN
  MATCH_MP_TAC SUBRING_GENERATED_MONO THEN SET_TAC[]);;

(* -------------------------------------------------------------------------- *)
(* The modular unit series of any level d <> 0 is integral over Q[j]: by      *)
(* induction, d = p * m with p prime and MODULAR_UNIT_SERIES_MUL, from the    *)
(* prime case ISINTEGRAL_ADJOIN_JQ_MODULAR_UNIT_SERIES.                       *)
(* -------------------------------------------------------------------------- *)
let ISINTEGRAL_ADJOIN_JQ_MODULAR_UNIT_SERIES_ANY = prove
 (`!d. ~(d = 0)
       ==> integral_element
            (subring_generated (laurent_field rational_field)
              (modular_jq rational_field INSERT
               IMAGE (laurent_const rational_field)
                     (ring_carrier rational_field)),
             laurent_field rational_field) I (modular_unit_series d)`,
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `d:num` THEN DISCH_TAC THEN DISCH_TAC THEN
  ASM_CASES_TAC `d = 1` THENL
   [ASM_REWRITE_TAC[MODULAR_UNIT_SERIES_ONE] THEN
    MATCH_MP_TAC INTEGRAL_ELEMENT_1 THEN
    SIMP_TAC[RING_HOMOMORPHISM_FROM_SUBRING_GENERATED; RING_HOMOMORPHISM_I];
    ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC o
    MATCH_MP PRIME_FACTOR) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `m:num` SUBST_ALL_TAC o
    REWRITE_RULE[divides]) THEN
  SUBGOAL_THEN `~(p = 0) /\ ~(m = 0) /\ m < p * m` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
    UNDISCH_TAC `~(p * m = 0)` THEN REWRITE_TAC[MULT_EQ_0; DE_MORGAN_THM] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ONCE_REWRITE_TAC[ARITH_RULE `m < p * m <=> 1 * m < p * m`] THEN
    REWRITE_TAC[LT_MULT_RCANCEL] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[MODULAR_UNIT_SERIES_MUL] THEN
  MATCH_MP_TAC INTEGRAL_ELEMENT_MUL THEN REPEAT CONJ_TAC THENL
   [SIMP_TAC[RING_HOMOMORPHISM_FROM_SUBRING_GENERATED; RING_HOMOMORPHISM_I];
    ASM_SIMP_TAC[ISINTEGRAL_ADJOIN_JQ_MODULAR_UNIT_SERIES];
    MATCH_MP_TAC INTEGRAL_ADJOIN_JQ_LAURENT_QEXPAND THEN
    ASM_SIMP_TAC[FIELD_RATIONAL_FIELD]]);;

(* -------------------------------------------------------------------------- *)
(* The same for the inverse of the modular unit series.                       *)
(* -------------------------------------------------------------------------- *)
let ISINTEGRAL_ADJOIN_JQ_MODULAR_UNIT_SERIES_INV_ANY = prove
 (`!d. ~(d = 0)
       ==> integral_element
            (subring_generated (laurent_field rational_field)
              (modular_jq rational_field INSERT
               IMAGE (laurent_const rational_field)
                     (ring_carrier rational_field)),
             laurent_field rational_field) I
            (ring_inv (laurent_field rational_field) (modular_unit_series d))`,
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `d:num` THEN DISCH_TAC THEN DISCH_TAC THEN
  ASM_CASES_TAC `d = 1` THENL
   [ASM_REWRITE_TAC[MODULAR_UNIT_SERIES_ONE; RING_INV_1] THEN
    MATCH_MP_TAC INTEGRAL_ELEMENT_1 THEN
    SIMP_TAC[RING_HOMOMORPHISM_FROM_SUBRING_GENERATED; RING_HOMOMORPHISM_I];
    ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC o
    MATCH_MP PRIME_FACTOR) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `m:num` SUBST_ALL_TAC o
    REWRITE_RULE[divides]) THEN
  SUBGOAL_THEN `~(p = 0) /\ ~(m = 0) /\ m < p * m` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
    UNDISCH_TAC `~(p * m = 0)` THEN REWRITE_TAC[MULT_EQ_0; DE_MORGAN_THM] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ONCE_REWRITE_TAC[ARITH_RULE `m < p * m <=> 1 * m < p * m`] THEN
    REWRITE_TAC[LT_MULT_RCANCEL] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[MODULAR_UNIT_SERIES_MUL] THEN
  MP_TAC(ISPECL [`laurent_field rational_field`; `laurent_field rational_field`;
                 `laurent_qexpand rational_field p`]
    FIELD_HOMOMORPHISM_INV) THEN
  ASM_SIMP_TAC[LAURENT_FIELD; FIELD_RATIONAL_FIELD;
               RING_HOMOMORPHISM_LAURENT_QEXPAND] THEN
  DISCH_TAC THEN
  ASM_SIMP_TAC[RING_INV_MUL; MODULAR_UNIT_SERIES_IN_CARRIER;
               LAURENT_QEXPAND; FIELD_RATIONAL_FIELD] THEN
  FIRST_X_ASSUM(fun th ->
    REWRITE_TAC[GSYM(MATCH_MP th (UNDISCH(SPEC `m:num`
      MODULAR_UNIT_SERIES_IN_CARRIER)))]) THEN
  MATCH_MP_TAC INTEGRAL_ELEMENT_MUL THEN REPEAT CONJ_TAC THENL
   [SIMP_TAC[RING_HOMOMORPHISM_FROM_SUBRING_GENERATED; RING_HOMOMORPHISM_I];
    ASM_SIMP_TAC[ISINTEGRAL_ADJOIN_JQ_MODULAR_UNIT_SERIES_INV];
    MATCH_MP_TAC INTEGRAL_ADJOIN_JQ_LAURENT_QEXPAND THEN
    ASM_SIMP_TAC[FIELD_RATIONAL_FIELD]]);;

(* -------------------------------------------------------------------------- *)
(* At a place w of a subfield of the Laurent field over k at which j is       *)
(* integral, an element x with x and its inverse integral over k[j] has       *)
(* order 0 (CURVE_ORD_INTEGRAL_ADJOIN).                                       *)
(* -------------------------------------------------------------------------- *)
let CURVE_ORD_EQ_0_OF_INTEGRAL_ADJOIN_JQ = prove
 (`!(k:A ring) t w x.
     field k /\
     curve_place (k,subfield_generated (laurent_field k) t)
                 (laurent_const k) w /\
     modular_jq k IN w /\
     x IN ring_carrier(subfield_generated (laurent_field k) t) /\
     integral_element
      (subring_generated (laurent_field k)
        (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k)),
       laurent_field k) I x /\
     integral_element
      (subring_generated (laurent_field k)
        (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k)),
       laurent_field k) I (ring_inv (laurent_field k) x)
     ==> curve_ord (subfield_generated (laurent_field k) t) w x = &0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_FIELD) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `IMAGE (laurent_const k) (ring_carrier k) SUBSET
    ring_carrier(subfield_generated (laurent_field (k:A ring)) t) /\
    w SUBSET ring_carrier(subfield_generated (laurent_field (k:A ring)) t)`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [curve_place]) THEN
    REWRITE_TAC[valuation_subring] THEN
    DISCH_THEN(STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP SUBRING_OF_IMP_SUBSET) THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension (k:A ring,subfield_generated (laurent_field k) t)
                    (laurent_const k)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_EXTENSION_INTO_INTERMEDIATE THEN
    EXISTS_TAC `laurent_field (k:A ring)` THEN
    ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
    ASM_REWRITE_TAC[field_extension] THEN
    MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[LAURENT_CONST; TRIVIAL_RING_10; FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_jq (k:A ring) IN
    ring_carrier(subfield_generated (laurent_field k) t)`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `subfield_generated (laurent_field (k:A ring)) t`;
    `laurent_const (k:A ring)`;
    `w:(((1->num)->A)#((1->num)->A)->bool)->bool`; `modular_jq (k:A ring)`;
    `x:((1->num)->A)#((1->num)->A)->bool`] CURVE_ORD_INTEGRAL_ADJOIN) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `laurent_field (k:A ring)`;
    `laurent_const (k:A ring)`;
    `ring_carrier(subfield_generated (laurent_field (k:A ring)) t)`;
    `modular_jq (k:A ring)`] INTEGRAL_ELEMENT_ADJOIN_SUBFIELD) THEN
  ASM_SIMP_TAC[SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED;
               SUBFIELD_SUBFIELD_GENERATED] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`laurent_field (k:A ring)`;
    `t:(((1->num)->A)#((1->num)->A)->bool)->bool`;
    `x:((1->num)->A)#((1->num)->A)->bool`]
    RING_INV_SUBFIELD_GENERATED_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[]);;

(* -------------------------------------------------------------------------- *)
(* The field k0 is any field with hq from rational_field; the modular        *)
(* function field is modular_function_field_bar k0 hq N; the images are      *)
(* taken by laurent_coeffmap (rational_field,k0) hq; a place v is            *)
(* curve_place (k0, ...) (laurent_const k0) v; j is integral at v when       *)
(* modular_jbar k0 hq IN v.                                                  *)
(* -------------------------------------------------------------------------- *)
let ORD_COEFF_EMB_MODULAR_UNIT_SERIES_EQ_0_OF_NOT_IS_CUSP = prove
 (`!(k0:B ring) (hq:real->B) N d w.
     field k0 /\ ring_homomorphism(rational_field,k0) hq /\
     ~(N = 0) /\ ~(d = 0) /\
     modular_unit_series d IN
     ring_carrier(x0_function_field_full rational_field N) /\
     curve_place (k0,modular_function_field_bar k0 hq N)
                 (laurent_const k0) w /\
     modular_jbar k0 hq IN w
     ==> curve_ord (modular_function_field_bar k0 hq N) w
          (laurent_coeffmap (rational_field,k0) hq (modular_unit_series d)) =
         &0`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `modular_jbar k0 (hq:real->B) = modular_jq k0`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [REWRITE_TAC[MODULAR_JBAR] THEN MATCH_MP_TAC MODULAR_JQ_COEFFMAP THEN
    ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[modular_function_field_bar;
                              laurent_base_change]) THEN
  REWRITE_TAC[modular_function_field_bar; laurent_base_change] THEN
  MATCH_MP_TAC CURVE_ORD_EQ_0_OF_INTEGRAL_ADJOIN_JQ THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[SUBSET] SUBFIELD_GENERATED_SUBSET_CARRIER) THEN
    REWRITE_TAC[IN_INTER; IN_UNION; IN_IMAGE] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[LAURENT_COEFFMAP; FIELD_RATIONAL_FIELD;
                   MODULAR_UNIT_SERIES_IN_CARRIER];
      DISJ2_TAC THEN EXISTS_TAC `modular_unit_series d` THEN
      ASM_REWRITE_TAC[]];
    MATCH_MP_TAC INTEGRAL_ADJOIN_JQ_LAURENT_COEFFMAP THEN
    ASM_SIMP_TAC[FIELD_RATIONAL_FIELD;
                 ISINTEGRAL_ADJOIN_JQ_MODULAR_UNIT_SERIES_ANY];
    MP_TAC(ISPECL [`laurent_field rational_field`; `laurent_field (k0:B ring)`;
                   `laurent_coeffmap (rational_field,k0) (hq:real->B)`]
      FIELD_HOMOMORPHISM_INV) THEN
    ASM_SIMP_TAC[LAURENT_FIELD; FIELD_RATIONAL_FIELD;
                 RING_HOMOMORPHISM_LAURENT_COEFFMAP] THEN
    DISCH_THEN(fun th ->
      REWRITE_TAC[GSYM(MATCH_MP th (UNDISCH(SPEC `d:num`
        MODULAR_UNIT_SERIES_IN_CARRIER)))]) THEN
    MATCH_MP_TAC INTEGRAL_ADJOIN_JQ_LAURENT_COEFFMAP THEN
    ASM_SIMP_TAC[FIELD_RATIONAL_FIELD;
                 ISINTEGRAL_ADJOIN_JQ_MODULAR_UNIT_SERIES_INV_ANY]]);;

(* -------------------------------------------------------------------------- *)
(* The prime level l = N = delta instance of the theorem above.              *)
(* -------------------------------------------------------------------------- *)

prioritize_real();;

the_interface := modcurve_unitseriesord_saved_interface;;
