(* ========================================================================= *)
(* The Gauss ring of the base-changed q-expansion function field and its     *)
(* reduction. For a field L with an algebra map h from Q, a valuation        *)
(* subring v of L and a reduction red of v onto a field kk with kernel       *)
(* the nonunits of v, the series f of the base change FF to L((q)) of        *)
(* qexp_function_field_c rational_field G with f * s = r for integral        *)
(* r, s (coefficients in v) and s of nonzero reduction form a valuation      *)
(* subring W of FF; laurent_red_loc is a ring homomorphism from W to         *)
(* kk((q)) with kernel the nonunits of W, it fixes constants and j, and      *)
(* when red is onto kk its image contains the q-expansion function           *)
(* field of G over kk.                                                       *)
(*                                                                           *)
(* On the reduction machinery of modcurve_charpred.ml, with two general      *)
(* lemmas on the reduction of integral Laurent series.                       *)
(*                                                                           *)
(* No new definitions, overloads or infix. Numeral priority: num, pinned     *)
(* after the needs; prioritize_real at the end and the interface is          *)
(* restored as the last line.                                                *)
(* ========================================================================= *)

let qexpresfield_gauss_saved_interface = !the_interface;;

type_invention_error := false;;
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
needs "ANT/integral.ml";;
needs "ANT/ideal_arith.ml";;
needs "Library/products.ml";;
needs "ANT/algmisc.ml";;
needs "ANT/dedekind.ml";;
needs "ANT/dedekind_struct.ml";;
needs "ANT/dedekind_local.ml";;
needs "ANT/dedekind_valuation.ml";;
needs "ANT/valuation_ring.ml";;
needs "Library/frag.ml";;
needs "Library/grouptheory.ml";;
needs "Library/ring_groups.ml";;
needs "Library/modules.ml";;
needs "Library/vectorspaces.ml";;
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
needs "Library/galois.ml";;
needs "Library/finite_fields.ml";;
needs "ANT/decomposition.ml";;
needs "ANT/relative_degree.ml";;
needs "ANT/nf_valuation.ml";;
needs "ANT/integrality.ml";;
needs "ANT/dedekind_kummer.ml";;
needs "Algebra/kahler.ml";;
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
needs "FLT/qexpresfield_int.ml";;
needs "FLT/modcurve_charpred.ml";;
type_invention_error := true;;

prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Reduction of integral series: an f in a subring R of L((q)) whose         *)
(* series have coefficients in v lies in the localization of R at the        *)
(* kernel of the coefficient map, and its reduction is its coefficient       *)
(* image.                                                                    *)
(* ------------------------------------------------------------------------- *)

let LAURENT_RED_LOC_EQ_COEFFMAP = prove
 (`!(l:B ring) (k:C ring) v (red:B->C) R f.
        field l /\ field k /\ v subring_of l /\
        ring_homomorphism(subring_generated l v,k) red /\
        R subring_of laurent_field l /\
        R SUBSET laurent_integral_coeffs l v /\
        f IN R
        ==> f IN laurent_localized_at_ker (l,k) red R /\
            laurent_red_loc (l,k) red R f = laurent_coeffmap (l,k) red f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `R subring_of laurent_field(l:B ring)` THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[subring_of; SUBSET] th)) THEN
  SUBGOAL_THEN
   `field(laurent_field(l:B ring)) /\ field(laurent_field(k:C ring))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[LAURENT_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:((1->num)->B)#((1->num)->B)->bool) IN laurent_integral_coeffs l v /\
    f IN ring_carrier(laurent_field l)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `R SUBSET laurent_integral_coeffs (l:B ring) v` THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_coeffmap (l,k) red (f:((1->num)->B)#((1->num)->B)->bool) IN
    ring_carrier(laurent_field(k:C ring))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `k:C ring`; `v:B->bool`; `red:B->C`;
                   `f:((1->num)->B)#((1->num)->B)->bool`]
      LAURENT_COEFFMAP_INTEGRAL) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_coeffmap (l:B ring,k:C ring) (red:B->C) (ring_1(laurent_field l)) =
    ring_1(laurent_field(k:C ring))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `k:C ring`; `v:B->bool`; `red:B->C`]
      LAURENT_COEFFMAP_INTEGRAL_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
    REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:((1->num)->B)#((1->num)->B)->bool) IN
    laurent_localized_at_ker (l,k) (red:B->C) R`
  ASSUME_TAC THENL
   [REWRITE_TAC[LAURENT_LOCALIZED_AT_KER; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY EXISTS_TAC [`f:((1->num)->B)#((1->num)->B)->bool`;
                          `ring_1(laurent_field(l:B ring))`] THEN
    ASM_SIMP_TAC[RING_MUL_RID; FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`l:B ring`; `k:C ring`; `v:B->bool`; `red:B->C`;
                 `R:(((1->num)->B)#((1->num)->B)->bool)->bool`;
                 `f:((1->num)->B)#((1->num)->B)->bool`]
    LAURENT_RED_LOC_UNIQUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
  MAP_EVERY EXISTS_TAC [`f:((1->num)->B)#((1->num)->B)->bool`;
                        `ring_1(laurent_field(l:B ring))`] THEN
  ASM_SIMP_TAC[RING_MUL_RID; FIELD_NONTRIVIAL]);;

(* ------------------------------------------------------------------------- *)
(* The q-series int_series_c of an integer sequence has coefficients in      *)
(* v, and the coefficient map sends it to the same q-series over k.          *)
(* ------------------------------------------------------------------------- *)

let LAURENT_COEFFMAP_INTEGRAL_INT_SERIES_C = prove
 (`!(l:B ring) (k:C ring) v (red:B->C) p.
        field l /\ field k /\ v subring_of l /\
        ring_homomorphism(subring_generated l v,k) red
        ==> int_series_c l p IN laurent_integral_coeffs l v /\
            laurent_coeffmap (l,k) red (int_series_c l p) = int_series_c k p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(\m:1->num. ring_of_int (l:B ring) ((p:(1->num)->int) m)) IN
    ring_carrier(powser_ring l (:1)) /\
    (\m:1->num. ring_of_int (k:C ring) (p m)) IN
    ring_carrier(powser_ring k (:1))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[POWSER_RING; IN_ELIM_THM; ring_powerseries; RING_OF_INT;
                SUBSET_UNIV; INFINITE] THEN
    MESON_TAC[HAS_SIZE_1; HAS_SIZE; FINITE_SUBSET; SUBSET_UNIV];
    ALL_TAC] THEN
  MP_TAC(ISPEC `l:B ring` LRF_EMBED) THEN
  MP_TAC(ISPEC `k:C ring` LRF_EMBED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `int_series_c (l:B ring) p IN laurent_integral_coeffs l v`
  ASSUME_TAC THENL
   [REWRITE_TAC[LAURENT_INTEGRAL_COEFFS; IN_ELIM_THM; INT_SERIES_C] THEN
    ASM_SIMP_TAC[LAURENT_COEFF_EMBED] THEN GEN_TAC THEN COND_CASES_TAC THEN
    REWRITE_TAC[COEFF] THEN ASM_SMT_TAC[IN_SUBRING_INT; subring_of];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC LAURENT_COEFFMAP_INTEGRAL_UNIQUE THEN
  EXISTS_TAC `v:B->bool` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[INT_SERIES_C] THEN ASM_SIMP_TAC[LAURENT_COEFF_EMBED] THEN
  FIRST_ASSUM(fun th -> MP_TAC(MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th) THEN
                        MP_TAC(MATCH_MP RING_HOMOMORPHISM_0 th)) THEN
  REWRITE_TAC[RING_OF_INT_SUBRING_GENERATED; SUBRING_GENERATED] THEN
  REPEAT DISCH_TAC THEN GEN_TAC THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[COEFF]);;

(* ------------------------------------------------------------------------- *)
(* Setting: L a field with an algebra map h from Q, v a valuation subring    *)
(* of L, red a ring homomorphism from v onto a field kk whose kernel is      *)
(* the set of nonunits of v; FF the base change to L((q)) of the             *)
(* q-expansion function field of G over Q.                                   *)
(* The series f of FF with f * s = r for integral r, s whose coefficient     *)
(* image of s is nonzero form a valuation subring W of FF (Gauss ring).      *)
(* ------------------------------------------------------------------------- *)

let VALUATION_SUBRING_GAUSS_QEXP_FUNCTION_FIELD_C =
  let xg_prim = prove
 (`!(L:B ring) (kk:C ring) (red:B->C) v y.
     field L /\ field kk /\ v subring_of L /\
     ring_homomorphism(subring_generated L v,kk) red /\
     (!a. a IN v ==> (red a = ring_0 kk <=> ~ring_unit (subring_generated L
       v) a)) /\
     y IN ring_carrier(laurent_field L) /\ (!n. laurent_coeff L n y IN v) /\
     (?n. ring_unit (subring_generated L v) (laurent_coeff L n y))
     ==> ~(laurent_coeffmap (L,kk) red y = ring_0(laurent_field kk))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`L:B ring`; `kk:C ring`; `v:B->bool`; `red:B->C`; `y:((1->
    num)->B)#((1->num)->B)->bool`]
    LAURENT_COEFFMAP_INTEGRAL) THEN
  ASM_REWRITE_TAC[LAURENT_INTEGRAL_COEFFS; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `n:int` o CONJUNCT2) THEN
  ASM_SIMP_TAC[LRF_COEFF_0] THEN ASM_MESON_TAC[]) in
  let xg_const = prove
 (`!(L:B ring) v c.
     field L /\ v subring_of L /\ c IN v
     ==> laurent_const L c IN laurent_integral_coeffs L v`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(c:B) IN ring_carrier L` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[LAURENT_INTEGRAL_COEFFS; IN_ELIM_THM; LAURENT_CONST] THEN
  GEN_TAC THEN COND_CASES_TAC THEN ASM_MESON_TAC[subring_of]) in
  let xg_id = RING_RULE
 `ring_mul (r:A ring) i (ring_mul r e (ring_mul r f y)) =
  ring_mul r (ring_mul r i f) (ring_mul r e y)` in
  let xg_inv_eq = prove
 (`!(K:A ring) f y0 x0 d e.
     field K /\ f IN ring_carrier K /\ ~(f = ring_0 K) /\
     y0 IN ring_carrier K /\ x0 IN ring_carrier K /\
     d IN ring_carrier K /\ e IN ring_carrier K /\
     ring_mul K e d = ring_1 K /\ ring_mul K f y0 = ring_mul K d x0
     ==> ring_mul K (ring_inv K f) x0 = ring_mul K e y0`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `x0 = ring_mul K e (ring_mul K f (y0:A))` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[RING_MUL_ASSOC; RING_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul K (ring_inv K f) f = ring_1 (K:A ring)` ASSUME_TAC
  THENL [ASM_SIMP_TAC[RING_MUL_LINV; FIELD_UNIT]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_mul K (ring_mul K (ring_inv K f) f) (ring_mul K e (y0:A))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC xg_id THEN ASM_SIMP_TAC[RING_INV];
    ASM_SIMP_TAC[RING_MUL_LID; RING_MUL]]) in
  prove
   (`!(L:B ring) (h:real->B) v (kk:C ring) (red:B->C) G.
     ring_homomorphism(rational_field,L) h /\
     valuation_subring L v /\ field kk /\
     ring_homomorphism(subring_generated L v,kk) red /\
     (!a. a IN v ==> (red a = ring_0 kk <=> ~ring_unit (subring_generated L
       v) a))
     ==> valuation_subring
          (laurent_base_change (rational_field,L) h
            (qexp_function_field_c rational_field G))
          (ring_carrier(laurent_base_change (rational_field,L) h
                         (qexp_function_field_c rational_field G)) INTER
           laurent_localized_at_ker (L,kk) red (laurent_integral_coeffs L v))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `field(L:B ring) /\ (v:B->bool) subring_of L` STRIP_ASSUME_TAC
    THENL [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
    SUBGOAL_THEN `field(laurent_field(L:B ring))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[LAURENT_FIELD]; ALL_TAC] THEN
    MP_TAC(ISPECL [`L:B ring`; `v:B->bool`] LAURENT_INTEGRAL_COEFFS_SUBRING)
      THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`L:B ring`; `kk:C ring`; `v:B->bool`; `red:B->C`;
                   `laurent_integral_coeffs (L:B ring) v`]
      LAURENT_LOCALIZED_AT_KER_SUBRING) THEN
    ASM_REWRITE_TAC[SUBSET_REFL] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!f r s. f IN ring_carrier(laurent_field L) /\
              r IN laurent_integral_coeffs L v /\
              s IN ring_carrier(laurent_field L) /\
              (!n. laurent_coeff L n s IN v) /\
              (?n. ring_unit (subring_generated L v) (laurent_coeff L n s)) /\
              ring_mul (laurent_field L) f s = r
              ==> f IN laurent_localized_at_ker (L,kk:C ring) red
                         (laurent_integral_coeffs (L:B ring) v)`
    (LABEL_TAC "loc") THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN
      REWRITE_TAC[LAURENT_LOCALIZED_AT_KER; IN_ELIM_THM] THEN
      ASM_REWRITE_TAC[] THEN
      MAP_EVERY EXISTS_TAC [`r:((1->num)->B)#((1->num)->B)->bool`; `s:((1->
        num)->B)#((1->num)->B)->bool`] THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [ASM_REWRITE_TAC[LAURENT_INTEGRAL_COEFFS; IN_ELIM_THM];
        MATCH_MP_TAC xg_prim THEN EXISTS_TAC `v:B->bool` THEN
        ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!a b. a IN laurent_integral_coeffs L v /\ b IN laurent_integral_coeffs L v
            ==> ring_mul (laurent_field L) a b IN
                laurent_integral_coeffs (L:B ring) v`
    ASSUME_TAC THENL [ASM_SMT_TAC[subring_of]; ALL_TAC] THEN
    SUBGOAL_THEN
     `laurent_base_change (rational_field,L:B ring) h
        (qexp_function_field_c rational_field G) =
      subfield_generated (laurent_field L)
        (IMAGE (laurent_const L) (ring_carrier L) UNION int_form_ratios_c L G)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C;
                   QEXP_FUNCTION_FIELD_C];
      ALL_TAC] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[th]) THEN
    ABBREV_TAC
     `S = IMAGE (laurent_const L) (ring_carrier L) UNION
          int_form_ratios_c (L:B ring) G` THEN
    REWRITE_TAC[valuation_subring] THEN
    ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; CONJUNCT2 SUBFIELD_GENERATED] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[SUBRING_OF_SUBFIELD_GENERATED_EQ] THEN CONJ_TAC THENL
       [MATCH_MP_TAC SUBRING_OF_INTER THEN
         ASM_REWRITE_TAC[SUBRING_SUBFIELD_GENERATED];
        SET_TAC[]];
      ALL_TAC] THEN
    X_GEN_TAC `f:((1->num)->B)#((1->num)->B)->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN `f IN ring_carrier(laurent_field(L:B ring))` ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBRING_SUBFIELD_GENERATED; subring_of; SUBSET]; ALL_TAC]
       THEN
    ASM_SIMP_TAC[RING_INV_SUBFIELD_GENERATED; FIELD_SUBFIELD_GENERATED] THEN
    MP_TAC(ISPECL [`L:B ring`; `h:real->B`; `v:B->bool`; `G:mat2->bool`;
                   `f:((1->num)->B)#((1->num)->B)->bool`]
      LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C_FRAC_FORM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:B` (X_CHOOSE_THEN `x0:((1->num)->B)#((1->num)->
      B)->bool`
      (X_CHOOSE_THEN `y0:((1->num)->B)#((1->num)->B)->bool`
        STRIP_ASSUME_TAC))) THEN
    SUBGOAL_THEN `x0 IN laurent_integral_coeffs (L:B ring) v /\
                  y0 IN laurent_integral_coeffs (L:B ring) v`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[LAURENT_INTEGRAL_COEFFS; IN_ELIM_THM]; ALL_TAC] THEN
    SUBGOAL_THEN `(c:B) IN v \/ ring_inv L c IN v` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[valuation_subring];
      DISJ1_TAC THEN ASM_REWRITE_TAC[IN_INTER] THEN
      USE_THEN "loc" MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC
       [`ring_mul (laurent_field L) (laurent_const L c) (x0:((1->num)->B)#((1->
         num)->B)->bool)`; `y0:((1->num)->B)#((1->num)->B)->bool`] THEN
      ASM_SIMP_TAC[xg_const] THEN ASM_SMT_TAC[];
      DISJ2_TAC THEN REWRITE_TAC[IN_INTER] THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`subfield_generated (laurent_field L) (S:(((1->num)->B)#
         ((1->num)->B)->bool)->bool)`;
                       `f:((1->num)->B)#((1->num)->B)->bool`] RING_INV) THEN
        ASM_SIMP_TAC[RING_INV_SUBFIELD_GENERATED; FIELD_SUBFIELD_GENERATED];
        ALL_TAC] THEN
      USE_THEN "loc" MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC
       [`ring_mul (laurent_field L) (laurent_const L (ring_inv L c)) (y0:((1->
         num)->B)#((1->num)->B)->bool)`;
        `x0:((1->num)->B)#((1->num)->B)->bool`] THEN
      ASM_SIMP_TAC[xg_const; RING_INV] THEN
      CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC xg_inv_eq THEN
      EXISTS_TAC `laurent_const L (c:B)` THEN
      ASM_SIMP_TAC[LAURENT_CONST; RING_INV] THEN
      SUBGOAL_THEN
       `ring_mul (laurent_field L) (laurent_const L (ring_inv L c))
                 (laurent_const L c) =
        laurent_const L (ring_mul L (ring_inv L c) (c:B))`
      SUBST1_TAC THENL
       [ASM_SMT_TAC[LAURENT_CONST; RING_HOMOMORPHISM_MUL; RING_INV];
        ASM_SIMP_TAC[RING_MUL_LINV; FIELD_UNIT] THEN
        ASM_SMT_TAC[LAURENT_CONST; RING_HOMOMORPHISM_1]]]);;

(* ------------------------------------------------------------------------- *)
(* The reduction laurent_red_loc is a ring homomorphism from the Gauss       *)
(* ring W of FF to kk((q)).                                                  *)
(* ------------------------------------------------------------------------- *)

let RING_HOMOMORPHISM_GAUSS_QEXP_FUNCTION_FIELD_C_RED_LOC =
  let xg2_sub = prove
 (`!(r:A ring) s w.
     w SUBSET ring_carrier(subfield_generated r s)
     ==> subring_generated (subfield_generated r s) w = subring_generated r w`,
  REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC[GSYM SUBRING_GENERATED_BY_SUBFIELD_GENERATED] THEN
  MATCH_MP_TAC SUBRING_GENERATED_IDEMPOT_GEN THEN
  ASM_REWRITE_TAC[SUBRING_GENERATED_BY_SUBFIELD_GENERATED]) in
  prove
   (`!(L:B ring) (h:real->B) v (kk:C ring) (red:B->C) G.
     ring_homomorphism(rational_field,L) h /\
     valuation_subring L v /\ field kk /\
     ring_homomorphism(subring_generated L v,kk) red /\
     (!a. a IN v ==> (red a = ring_0 kk <=> ~ring_unit (subring_generated L
       v) a))
     ==> ring_homomorphism
          (subring_generated
            (laurent_base_change (rational_field,L) h
              (qexp_function_field_c rational_field G))
            (ring_carrier(laurent_base_change (rational_field,L) h
                           (qexp_function_field_c rational_field G)) INTER
             laurent_localized_at_ker (L,kk) red (laurent_integral_coeffs L v)),
           laurent_field kk)
          (laurent_red_loc (L,kk) red (laurent_integral_coeffs L v))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `field(L:B ring) /\ (v:B->bool) subring_of L` STRIP_ASSUME_TAC
    THENL [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
    SUBGOAL_THEN
     `laurent_base_change (rational_field,L:B ring) h
        (qexp_function_field_c rational_field G) =
      subfield_generated (laurent_field L)
        (IMAGE (laurent_const L) (ring_carrier L) UNION int_form_ratios_c L G)`
    (fun th -> REWRITE_TAC[th]) THENL
     [ASM_SIMP_TAC[LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C;
                   QEXP_FUNCTION_FIELD_C];
      ALL_TAC] THEN
    SIMP_TAC[xg2_sub; INTER_SUBSET] THEN
    MP_TAC(ISPECL [`L:B ring`; `kk:C ring`; `v:B->bool`; `red:B->C`;
                   `laurent_integral_coeffs (L:B ring) v`]
      LAURENT_RED_LOC_HOMOMORPHISM) THEN
    ASM_SIMP_TAC[LAURENT_INTEGRAL_COEFFS_SUBRING; SUBSET_REFL] THEN
    DISCH_THEN(MP_TAC o SPEC
     `ring_carrier(subfield_generated (laurent_field L)
        (IMAGE (laurent_const L) (ring_carrier L) UNION
         int_form_ratios_c (L:B ring) G)) INTER
      laurent_localized_at_ker (L,kk:C ring) red (laurent_integral_coeffs L
        v)` o
      MATCH_MP RING_HOMOMORPHISM_FROM_SUBRING_GENERATED) THEN
    SIMP_TAC[SUBRING_GENERATED_IDEMPOT; INTER_SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* An f in the Gauss ring W reduces to 0 exactly when f is not a unit of     *)
(* W.                                                                        *)
(* ------------------------------------------------------------------------- *)

let GAUSS_QEXP_FUNCTION_FIELD_C_RED_LOC_EQ_0 = prove
 (`!(L:B ring) (h:real->B) v (kk:C ring) (red:B->C) G f.
     ring_homomorphism(rational_field,L) h /\
     valuation_subring L v /\ field kk /\
     ring_homomorphism(subring_generated L v,kk) red /\
     (!a. a IN v ==> (red a = ring_0 kk <=> ~ring_unit (subring_generated L
       v) a)) /\
     f IN ring_carrier(laurent_base_change (rational_field,L) h
                        (qexp_function_field_c rational_field G)) INTER
          laurent_localized_at_ker (L,kk) red (laurent_integral_coeffs L v)
     ==> (laurent_red_loc (L,kk) red (laurent_integral_coeffs L v) f =
          ring_0(laurent_field kk) <=>
          ~ring_unit
            (subring_generated
              (laurent_base_change (rational_field,L) h
                (qexp_function_field_c rational_field G))
              (ring_carrier(laurent_base_change (rational_field,L) h
                             (qexp_function_field_c rational_field G)) INTER
               laurent_localized_at_ker (L,kk) red
                 (laurent_integral_coeffs L v))) f)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_INTER] THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(L:B ring) /\ (v:B->bool) subring_of L` STRIP_ASSUME_TAC
  THENL [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN `field(laurent_field(L:B ring)) /\ field(laurent_field(kk:C
    ring))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[LAURENT_FIELD]; ALL_TAC] THEN
  MP_TAC(SPECL [`L:B ring`; `h:real->B`; `v:B->bool`; `kk:C ring`; `red:B->C`;
                `G:mat2->bool`]
                  VALUATION_SUBRING_GAUSS_QEXP_FUNCTION_FIELD_C) THEN
  MP_TAC(SPECL [`L:B ring`; `h:real->B`; `v:B->bool`; `kk:C ring`; `red:B->C`;
                `G:mat2->bool`]
    RING_HOMOMORPHISM_GAUSS_QEXP_FUNCTION_FIELD_C_RED_LOC) THEN
  ASM_REWRITE_TAC[valuation_subring] THEN
  SUBGOAL_THEN
   `laurent_base_change (rational_field,L:B ring) h
      (qexp_function_field_c rational_field G) =
    subfield_generated (laurent_field L)
      (IMAGE (laurent_const L) (ring_carrier L) UNION int_form_ratios_c L G)`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th]) THENL
   [ASM_SIMP_TAC[LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C;
                 QEXP_FUNCTION_FIELD_C];
    ALL_TAC] THEN
  ABBREV_TAC
   `S = IMAGE (laurent_const L) (ring_carrier L) UNION
        int_form_ratios_c (L:B ring) G` THEN
  ABBREV_TAC `R = laurent_integral_coeffs (L:B ring) v` THEN
  ABBREV_TAC `res = laurent_red_loc (L:B ring,kk:C ring) red R` THEN
  ABBREV_TAC `W = laurent_localized_at_ker (L:B ring,kk:C ring) red R` THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `IMAGE (laurent_const L) (ring_carrier
    L) UNION
        int_form_ratios_c (L:B ring) G = S`]) THEN
  DISCH_THEN(LABEL_TAC "hom") THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_UNIT_SUBRING_GENERATED; FIELD_UNIT] THEN
  ASM_REWRITE_TAC[IN_INTER] THEN
  REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED] THEN
  SUBGOAL_THEN `f IN ring_carrier(laurent_field(L:B ring))` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBRING_SUBFIELD_GENERATED; subring_of; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `R subring_of laurent_field(L:B ring) /\
                R SUBSET laurent_integral_coeffs L v`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "R" THEN ASM_SIMP_TAC[LAURENT_INTEGRAL_COEFFS_SUBRING;
                                     SUBSET_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?r s. r IN R /\ s IN R /\
          ~(laurent_coeffmap (L,kk) red s = ring_0(laurent_field(kk:C ring))) /\
          ring_mul (laurent_field L) f s = (r:((1->num)->B)#((1->num)->B)->
            bool)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(f:((1->num)->B)#((1->num)->B)->bool) IN W` THEN EXPAND_TAC
     "W" THEN
    REWRITE_TAC[LAURENT_LOCALIZED_AT_KER; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z:((1->num)->B)#((1->num)->B)->bool. z IN R ==> laurent_coeffmap (L,kk)
     red z IN
                   ring_carrier(laurent_field(kk:C ring))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[LAURENT_COEFFMAP_INTEGRAL; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `res (f:((1->num)->B)#((1->num)->B)->bool) IN
     ring_carrier(laurent_field(kk:C ring)) /\
    ring_mul (laurent_field kk) (res f) (laurent_coeffmap (L,kk) red s) =
    laurent_coeffmap (L,kk) red (r:((1->num)->B)#((1->num)->B)->bool)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "res" THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`L:B ring`; `kk:C ring`; `v:B->bool`; `red:B->C`;
                     `R:(((1->num)->B)#((1->num)->B)->bool)->bool`; `f:((1->
                       num)->B)#((1->num)->B)->bool`] LAURENT_RED_LOC_UNIQUE);
      MP_TAC(ISPECL [`L:B ring`; `kk:C ring`; `v:B->bool`; `red:B->C`;
                     `R:(((1->num)->B)#((1->num)->B)->bool)->bool`; `f:((1->
                       num)->B)#((1->num)->B)->bool`; `r:((1->num)->B)#((1->
                         num)->B)->bool`; `s:((1->num)->B)#((1->num)->B)->bool`]
        LAURENT_RED_LOC_SPEC)] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN STRIP_TAC THEN
    USE_THEN "hom" (MP_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
    USE_THEN "hom" (MP_TAC o SPECL
      [`f:((1->num)->B)#((1->num)->B)->bool`; `ring_inv (subfield_generated
        (laurent_field L) S) (f:((1->num)->B)#((1->num)->B)->bool)`] o
      MATCH_MP RING_HOMOMORPHISM_MUL) THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; IN_INTER;
                 CONJUNCT2 SUBRING_GENERATED] THEN
    ASM_SIMP_TAC[RING_MUL_RINV; FIELD_UNIT; CONJUNCT2 SUBFIELD_GENERATED] THEN
    DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN
     `res (ring_inv (subfield_generated (laurent_field L) S) (f:((1->num)->B)#
       ((1->num)->B)->bool)) IN
      ring_carrier(laurent_field(kk:C ring))`
    ASSUME_TAC THENL
     [USE_THEN "hom" (MP_TAC o CONJUNCT1 o REWRITE_RULE[ring_homomorphism]) THEN
      ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; SUBSET; FORALL_IN_IMAGE;
                   IN_INTER];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_LZERO] THEN ASM_SMT_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `~(laurent_coeffmap (L,kk) red (r:((1->num)->B)#((1->num)->B)->bool) =
     ring_0(laurent_field(kk:C ring)))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `ring_mul (laurent_field (kk:C ring)) (res (f:((1->num)->B)#((1->num)->
       B)->bool))
        (laurent_coeffmap (L,kk) red (s:((1->num)->B)#((1->num)->B)->bool)) =
      laurent_coeffmap (L,kk) red (r:((1->num)->B)#((1->num)->B)->bool)` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[FIELD_MUL_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(f = ring_0(laurent_field(L:B ring)))` ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN
     `(s:((1->num)->B)#((1->num)->B)->bool) IN ring_carrier(laurent_field(L:B
       ring))`
    ASSUME_TAC THENL
     [UNDISCH_TAC `R subring_of laurent_field(L:B ring)` THEN
      REWRITE_TAC[subring_of; SUBSET] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    UNDISCH_TAC
     `~(laurent_coeffmap (L,kk) red (r:((1->num)->B)#((1->num)->B)->bool) =
       ring_0(laurent_field(kk:C ring)))` THEN
    UNDISCH_TAC
     `ring_mul (laurent_field L) f (s:((1->num)->B)#((1->num)->B)->bool) = r`
       THEN
    ASM_SIMP_TAC[RING_MUL_LZERO] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`L:B ring`; `kk:C ring`; `v:B->bool`; `red:B->C`]
      LAURENT_COEFFMAP_INTEGRAL_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_0)
      THEN
    REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_INV_SUBFIELD_GENERATED] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`subfield_generated (laurent_field L) (S:(((1->num)->B)#
     ((1->num)->B)->bool)->bool)`;
                   `f:((1->num)->B)#((1->num)->B)->bool`] RING_INV) THEN
    ASM_SIMP_TAC[RING_INV_SUBFIELD_GENERATED; CONJUNCT2 SUBFIELD_GENERATED];
    ALL_TAC] THEN
  EXPAND_TAC "W" THEN REWRITE_TAC[LAURENT_LOCALIZED_AT_KER; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[RING_INV] THEN
  MAP_EVERY EXISTS_TAC [`s:((1->num)->B)#((1->num)->B)->bool`; `r:((1->num)->
    B)#((1->num)->B)->bool`] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(s:((1->num)->B)#((1->num)->B)->bool) IN ring_carrier(laurent_field(L:B
     ring))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `R subring_of laurent_field(L:B ring)` THEN
    REWRITE_TAC[subring_of; SUBSET] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC
   `ring_mul (laurent_field L) f (s:((1->num)->B)#((1->num)->B)->bool) = r` THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV; RING_MUL_LINV; FIELD_UNIT;
               RING_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* The constants c in v and the q-expansion of j lie in the Gauss ring W     *)
(* and reduce to the constant red c and to the q-expansion of j over kk.     *)
(* ------------------------------------------------------------------------- *)

let GAUSS_QEXP_FUNCTION_FIELD_C_CONST_MODULAR_JQ = prove
 (`!(L:B ring) (h:real->B) v (kk:C ring) (red:B->C) G.
     ring_homomorphism(rational_field,L) h /\
     valuation_subring L v /\ field kk /\
     ring_homomorphism(subring_generated L v,kk) red /\
     G SUBSET group_carrier modular_group
     ==> (!a. a IN v
              ==> laurent_const L a IN
                  ring_carrier(laurent_base_change (rational_field,L) h
                                 (qexp_function_field_c rational_field G))
                                     INTER
                  laurent_localized_at_ker (L,kk) red
                    (laurent_integral_coeffs L v) /\
                  laurent_red_loc (L,kk) red (laurent_integral_coeffs L v)
                    (laurent_const L a) = laurent_const kk (red a)) /\
         modular_jq L IN
         ring_carrier(laurent_base_change (rational_field,L) h
                        (qexp_function_field_c rational_field G)) INTER
         laurent_localized_at_ker (L,kk) red (laurent_integral_coeffs L v) /\
         laurent_red_loc (L,kk) red (laurent_integral_coeffs L v)
           (modular_jq L) = modular_jq kk`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(L:B ring) /\ (v:B->bool) subring_of L` STRIP_ASSUME_TAC
  THENL [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN
   `field(laurent_field(L:B ring)) /\ field(laurent_field(kk:C ring))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[LAURENT_FIELD]; ALL_TAC] THEN
  ASM_SIMP_TAC[LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C;
               QEXP_FUNCTION_FIELD_C] THEN
  MP_TAC(ISPECL [`L:B ring`; `v:B->bool`] LAURENT_INTEGRAL_COEFFS_SUBRING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`L:B ring`; `kk:C ring`; `v:B->bool`; `red:B->C`;
                 `laurent_integral_coeffs (L:B ring) v`]
    LAURENT_RED_LOC_EQ_COEFFMAP) THEN
  ASM_REWRITE_TAC[SUBSET_REFL] THEN DISCH_TAC THEN
  MP_TAC(ISPEC `L:B ring` LAURENT_CONST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  MP_TAC(ISPEC `L:B ring` MODULAR_JQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  SUBGOAL_THEN `modular_jq (L:B ring) IN laurent_integral_coeffs L v`
  ASSUME_TAC THENL
   [REWRITE_TAC[LAURENT_INTEGRAL_COEFFS; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[] THEN GEN_TAC THEN COND_CASES_TAC THEN
    ASM_SMT_TAC[IN_SUBRING_INT; subring_of];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `a:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(a:B) IN ring_carrier L` ASSUME_TAC THENL
     [UNDISCH_TAC `(v:B->bool) subring_of L` THEN
      REWRITE_TAC[subring_of; SUBSET] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `laurent_const (L:B ring) a IN laurent_integral_coeffs L v`
    ASSUME_TAC THENL
     [REWRITE_TAC[LAURENT_INTEGRAL_COEFFS; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[] THEN GEN_TAC THEN COND_CASES_TAC THEN
      ASM_SMT_TAC[subring_of];
      ALL_TAC] THEN
    ASM_SIMP_TAC[IN_INTER] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN ASM_SIMP_TAC[] THEN
      REWRITE_TAC[IN_UNION] THEN DISJ1_TAC THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`L:B ring`; `kk:C ring`; `v:B->bool`; `red:B->C`; `a:B`]
        LAURENT_COEFFMAP_INTEGRAL_CONST) THEN
      ASM_REWRITE_TAC[]];
    ASM_SIMP_TAC[IN_INTER] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[IN_UNION] THEN DISJ2_TAC THEN
    MATCH_MP_TAC MODULAR_JQ_IN_INT_FORM_RATIOS_C THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`L:B ring`; `kk:C ring`; `v:B->bool`; `red:B->C`]
      MODULAR_JQ_COEFFMAP_INTEGRAL) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* When red is onto kk, every element of the q-expansion function field      *)
(* of G over kk is the reduction of an element of the Gauss ring W.          *)
(* ------------------------------------------------------------------------- *)

let EXISTS_GAUSS_QEXP_FUNCTION_FIELD_C_RED_LOC_EQ = prove
 (`!(L:B ring) (h:real->B) v (kk:C ring) (red:B->C) G z.
     ring_homomorphism(rational_field,L) h /\
     valuation_subring L v /\ field kk /\
     ring_homomorphism(subring_generated L v,kk) red /\
     (!a. a IN v ==> (red a = ring_0 kk <=> ~ring_unit (subring_generated L
       v) a)) /\
     (!c. c IN ring_carrier kk ==> ?a. a IN v /\ red a = c) /\
     G SUBSET group_carrier modular_group /\
     z IN ring_carrier(qexp_function_field_c kk G)
     ==> ?f. f IN ring_carrier(laurent_base_change (rational_field,L) h
                                (qexp_function_field_c rational_field G)) INTER
              laurent_localized_at_ker (L,kk) red (laurent_integral_coeffs L
                v) /\
             laurent_red_loc (L,kk) red (laurent_integral_coeffs L v) f = z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(L:B ring) /\ (v:B->bool) subring_of L` STRIP_ASSUME_TAC
  THENL [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN
   `field(laurent_field(L:B ring)) /\ field(laurent_field(kk:C ring))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[LAURENT_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_coeffmap (L:B ring,kk:C ring) (red:B->C) (ring_0(laurent_field L)) =
    ring_0(laurent_field kk)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`L:B ring`; `kk:C ring`; `v:B->bool`; `red:B->C`]
      LAURENT_COEFFMAP_INTEGRAL_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
    REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED];
    ALL_TAC] THEN
  MP_TAC(SPECL [`L:B ring`; `h:real->B`; `v:B->bool`; `kk:C ring`; `red:B->C`;
                `G:mat2->bool`]
                  VALUATION_SUBRING_GAUSS_QEXP_FUNCTION_FIELD_C) THEN
  MP_TAC(SPECL [`L:B ring`; `h:real->B`; `v:B->bool`; `kk:C ring`; `red:B->C`;
                `G:mat2->bool`]
    RING_HOMOMORPHISM_GAUSS_QEXP_FUNCTION_FIELD_C_RED_LOC) THEN
  MP_TAC(SPECL [`L:B ring`; `h:real->B`; `v:B->bool`; `kk:C ring`; `red:B->C`;
                `G:mat2->bool`] GAUSS_QEXP_FUNCTION_FIELD_C_RED_LOC_EQ_0) THEN
  MP_TAC(SPECL [`L:B ring`; `h:real->B`; `v:B->bool`; `kk:C ring`; `red:B->C`;
                `G:mat2->bool`] GAUSS_QEXP_FUNCTION_FIELD_C_CONST_MODULAR_JQ)
                  THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `FF = laurent_base_change (rational_field,L:B ring) h
           (qexp_function_field_c rational_field G)` THEN
  ABBREV_TAC `R = laurent_integral_coeffs (L:B ring) v` THEN
  ABBREV_TAC `res = laurent_red_loc (L:B ring,kk:C ring) red R` THEN
  ABBREV_TAC `W = laurent_localized_at_ker (L:B ring,kk:C ring) red R` THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(LABEL_TAC "eq0") THEN
  DISCH_THEN(LABEL_TAC "hom") THEN
  DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[valuation_subring]) THEN
  SUBGOAL_THEN `R subring_of laurent_field(L:B ring)` ASSUME_TAC THENL
   [EXPAND_TAC "R" THEN ASM_SIMP_TAC[LAURENT_INTEGRAL_COEFFS_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (res:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->C)#((1->num)->
     C)->bool)) (ring_carrier FF INTER W) subring_of
    laurent_field(kk:C ring)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subring_generated FF (ring_carrier FF INTER (W:(((1->num)->
     B)#((1->num)->B)->bool)->bool))`;
                   `laurent_field(kk:C ring)`; `res:(((1->num)->B)#((1->num)->
                     B)->bool)->(((1->num)->C)#((1->num)->C)->bool)`;
                   `ring_carrier(subring_generated FF
                      (ring_carrier FF INTER (W:(((1->num)->B)#((1->num)->B)->
                        bool)->bool)))`]
      SUBRING_OF_HOMOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_OF; CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (res:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->C)#((1->num)->
     C)->bool)) (ring_carrier FF INTER W) subfield_of
    laurent_field(kk:C ring)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBFIELD_OF_FIELD_INV THEN ASM_REWRITE_TAC[FORALL_IN_IMAGE]
     THEN
    X_GEN_TAC `f:(((1->num)->B)#((1->num)->B)->bool)` THEN DISCH_TAC THEN
    ASM_CASES_TAC `(res:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->C)#
      ((1->num)->C)->bool)) f = ring_0(laurent_field kk)` THENL
     [ASM_REWRITE_TAC[RING_INV_0] THEN
      UNDISCH_TAC
       `IMAGE (res:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->C)#((1->
         num)->C)->bool)) (ring_carrier FF INTER W) subring_of
        laurent_field(kk:C ring)` THEN
      SIMP_TAC[subring_of];
      ALL_TAC] THEN
    REMOVE_THEN "eq0" (MP_TAC o SPEC `f:(((1->num)->B)#((1->num)->B)->bool)`)
      THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    USE_THEN "hom" (MP_TAC o SPEC `f:(((1->num)->B)#((1->num)->B)->bool)` o
      MATCH_MP RING_HOMOMORPHISM_INV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN
    MP_TAC(ISPECL [`subring_generated FF (ring_carrier FF INTER (W:(((1->num)->
      B)#((1->num)->B)->bool)->bool))`;
                   `f:(((1->num)->B)#((1->num)->B)->bool)`] RING_INV) THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (laurent_const kk) (ring_carrier kk) UNION
    int_form_ratios_c (kk:C ring) G SUBSET
    IMAGE (res:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->C)#((1->num)->
      C)->bool)) (ring_carrier FF INTER W)`
  ASSUME_TAC THENL
   [REWRITE_TAC[UNION_SUBSET] THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `c:C` THEN
      DISCH_TAC THEN
      SUBGOAL_THEN `?a:B. a IN v /\ (red:B->C) a = c` STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      UNDISCH_TAC `(red:B->C) a = c` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `laurent_const (L:B ring) a` THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; INT_FORM_RATIOS_C; IN_ELIM_THM] THEN
    X_GEN_TAC `x:(((1->num)->C)#((1->num)->C)->bool)` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`L:B ring`; `kk:C ring`; `v:B->bool`; `red:B->C`;
                   `pf:(1->num)->int`]
                     LAURENT_COEFFMAP_INTEGRAL_INT_SERIES_C) THEN
    MP_TAC(ISPECL [`L:B ring`; `kk:C ring`; `v:B->bool`; `red:B->C`;
                   `pg:(1->num)->int`]
                     LAURENT_COEFFMAP_INTEGRAL_INT_SERIES_C) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `int_series_c (L:B ring) pf IN ring_carrier(laurent_field L) /\
      int_series_c (L:B ring) pg IN ring_carrier(laurent_field L)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `R subring_of laurent_field(L:B ring)` THEN
      REWRITE_TAC[subring_of; SUBSET] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `int_series_c (kk:C ring) pf IN ring_carrier(laurent_field kk) /\
      int_series_c (kk:C ring) pg IN ring_carrier(laurent_field kk)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(ISPECL [`L:B ring`; `kk:C ring`; `v:B->bool`; `red:B->C`;
                       `int_series_c (L:B ring) pf`] LAURENT_COEFFMAP_INTEGRAL);
        MP_TAC(ISPECL [`L:B ring`; `kk:C ring`; `v:B->bool`; `red:B->C`;
                       `int_series_c (L:B ring) pg`]
                         LAURENT_COEFFMAP_INTEGRAL)] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(int_series_c (L:B ring) pg = ring_0(laurent_field L))`
    ASSUME_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC `~(int_series_c (kk:C ring) pg = ring_0(laurent_field kk))`
        THEN
      REWRITE_TAC[] THEN
      UNDISCH_TAC
       `laurent_coeffmap (L:B ring,kk:C ring) (red:B->C) (int_series_c L pg) =
        int_series_c kk pg` THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
      ALL_TAC] THEN
    ABBREV_TAC
     `F0 = ring_div (laurent_field L) (int_series_c (L:B ring) pf)
                    (int_series_c L pg)` THEN
    SUBGOAL_THEN
     `(F0:(((1->num)->B)#((1->num)->B)->bool)) IN ring_carrier(laurent_field
       L) /\
      ring_mul (laurent_field L) F0 (int_series_c (L:B ring) pg) =
      int_series_c L pf`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "F0" THEN
      MP_TAC(ASSUME `field(laurent_field(L:B ring))`) THEN
      MP_TAC(ASSUME
       `int_series_c (L:B ring) pf IN ring_carrier(laurent_field L)`) THEN
      MP_TAC(ASSUME
       `int_series_c (L:B ring) pg IN ring_carrier(laurent_field L)`) THEN
      MP_TAC(ASSUME
       `~(int_series_c (L:B ring) pg = ring_0(laurent_field L))`) THEN
      SIMP_TAC[RING_DIV; ring_div; GSYM RING_MUL_ASSOC; RING_MUL_LINV;
               FIELD_UNIT; RING_INV; RING_MUL; RING_MUL_RID];
      ALL_TAC] THEN
    SUBGOAL_THEN `(F0:(((1->num)->B)#((1->num)->B)->bool)) IN W` ASSUME_TAC
      THENL
     [EXPAND_TAC "W" THEN REWRITE_TAC[LAURENT_LOCALIZED_AT_KER; IN_ELIM_THM]
       THEN
      ASM_REWRITE_TAC[] THEN
      MAP_EVERY EXISTS_TAC [`int_series_c (L:B ring) pf`;
                            `int_series_c (L:B ring) pg`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(F0:(((1->num)->B)#((1->num)->B)->bool)) IN ring_carrier
      FF` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`L:B ring`; `h:real->B`; `G:mat2->bool`]
        LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C) THEN
      ASM_REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[IN_UNION] THEN DISJ2_TAC THEN
      REWRITE_TAC[INT_FORM_RATIOS_C; IN_ELIM_THM] THEN
      MAP_EVERY EXISTS_TAC [`w:num`; `f:complex->complex`; `g:complex->complex`;
                            `pf:(1->num)->int`; `pg:(1->num)->int`] THEN
      ASM_REWRITE_TAC[] THEN EXPAND_TAC "F0" THEN REFL_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`L:B ring`; `kk:C ring`; `v:B->bool`; `red:B->C`;
                   `R:((((1->num)->B)#((1->num)->B)->bool)->bool)`; `F0:(((1->
                     num)->B)#((1->num)->B)->bool)`; `int_series_c (L:B ring)
                       pf`;
                   `int_series_c (L:B ring) pg`] LAURENT_RED_LOC_SPEC) THEN
    MP_TAC(ISPECL [`L:B ring`; `kk:C ring`; `v:B->bool`; `red:B->C`;
                   `R:((((1->num)->B)#((1->num)->B)->bool)->bool)`; `F0:(((1->
                     num)->B)#((1->num)->B)->bool)`] LAURENT_RED_LOC_UNIQUE)
                       THEN
    ASM_REWRITE_TAC[SUBSET_REFL] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `F0:(((1->num)->B)#((1->num)->
      B)->bool)` THEN
    ASM_REWRITE_TAC[IN_INTER] THEN
    UNDISCH_TAC
     `ring_mul (laurent_field kk) ((res:(((1->num)->B)#((1->num)->B)->bool)->
       (((1->num)->C)#((1->num)->C)->bool)) F0) (int_series_c kk pg) =
      int_series_c (kk:C ring) pf` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[ring_div; GSYM RING_MUL_ASSOC; RING_MUL_RINV; FIELD_UNIT;
                 RING_INV; RING_MUL_RID];
    ALL_TAC] THEN
  UNDISCH_TAC `(z:(((1->num)->C)#((1->num)->C)->bool)) IN
    ring_carrier(qexp_function_field_c kk G)` THEN
  REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
  MP_TAC(ISPECL [`laurent_field(kk:C ring)`;
                 `IMAGE (res:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->
                   C)#((1->num)->C)->bool)) (ring_carrier FF INTER W)`;
                 `IMAGE (laurent_const kk) (ring_carrier kk) UNION
                  int_form_ratios_c (kk:C ring) G`]
    SUBFIELD_GENERATED_MINIMAL) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET] THEN
  DISCH_THEN(fun th -> DISCH_THEN(MP_TAC o MATCH_MP th)) THEN
  REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[]);;

prioritize_real();;

the_interface := qexpresfield_gauss_saved_interface;;
