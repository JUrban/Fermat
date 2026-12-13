(* ========================================================================== *)
(* Places of the function field of X_0(N) in characteristic l agreeing on a  *)
(* chart of a fibre model: two places containing j (resp. 1/j) whose         *)
(* nonunits agree on the image of the finite (resp. infinite) chart are      *)
(* equal, through the integral closure of k[t] (a Dedekind domain) and the   *)
(* equality of valuation subrings over a Dedekind domain.                    *)
(* ========================================================================== *)
(* Pruned for this repository: 2 of the 4 theorems of this file are kept.    *)

let fibremodelplaceeq_saved_interface = !the_interface;;

type_invention_error := false;;
needs "Library/frag.ml";;
needs "Library/wo.ml";;
needs "Library/card.ml";;
needs "Library/prime.ml";;
needs "Library/grouptheory.ml";;
needs "Library/products.ml";;
needs "Library/floor.ml";;
needs "Multivariate/misc.ml";;
needs "Library/iter.ml";;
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
needs "Library/binomial.ml";;
needs "Multivariate/complex_algebra.ml";;
needs "Multivariate/complexes.ml";;
needs "Multivariate/canal.ml";;
needs "Multivariate/transcendentals.ml";;
needs "Multivariate/realanalysis.ml";;
needs "Multivariate/moretop.ml";;
needs "Multivariate/cauchy.ml";;
needs "Library/pocklington.ml";;
needs "100/perfect.ml";;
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
needs "Algebra/hopf.ml";;
needs "FLT/modcurve_x0degree.ml";;
needs "FLT/modcurve_fibremodel.ml";;
needs "FLT/smoothcurves.ml";;
needs "FLT/valuation_algebra_lemmas.ml";;
prioritize_real();;
needs "FLT/curveholomorphy.ml";;
needs "FLT/modcurve_jq.ml";;
needs "FLT/curveplace.ml";;
needs "FLT/twochart.ml";;
needs "FLT/modcurve_jqcoeff.ml";;
type_invention_error := true;;

prioritize_num();;

(* -------------------------------------------------------------------------- *)
(* CURVE_PLACE_EQ_OF_INTEGRAL_CLOSURE_NONUNITS: for a function field l        *)
(* over k, finite and separable over k(t) with t transcendental, two          *)
(* places containing t whose nonunits agree on the integral closure of        *)
(* k[t] in l are equal (the closure is Dedekind with fraction field l).       *)
(* -------------------------------------------------------------------------- *)
let CURVE_PLACE_EQ_OF_INTEGRAL_CLOSURE_NONUNITS = prove
 (`!k l (h:A->B) t w1 w2.
        field_extension (k,l) h /\ transcendental_over (k,l) h t /\
        finite_extension
         (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l) I /\
        separable_extension
         (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l) I /\
        curve_place (k,l) h w1 /\ curve_place (k,l) h w2 /\
        t IN w1 /\ t IN w2 /\
        (!x. integral_element
               (subring_generated l (t INSERT IMAGE h (ring_carrier k)),l) I x
             ==> (x IN w1 /\ (x = ring_0 l \/ ~(ring_inv l x IN w1)) <=>
                  x IN w2 /\ (x = ring_0 l \/ ~(ring_inv l x IN w2))))
        ==> w1 = w2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (l:B ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism
     (subring_generated l (t INSERT IMAGE (h:A->B) (ring_carrier k)),l) I`
  ASSUME_TAC THENL
   [REWRITE_TAC[I_DEF; RING_HOMOMORPHISM_INCLUSION]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`]
    CURVE_INTEGRAL_CLOSURE_ADJOIN_DEDEKIND) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `{y:B | integral_element
            (subring_generated l (t INSERT IMAGE (h:A->B) (ring_carrier k)),
             l) I y} subring_of l`
  MP_TAC THENL
   [MATCH_MP_TAC INTEGRAL_CLOSURE_SUBRING THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. curve_place (k,l) (h:A->B) w /\ t IN w
        ==> {y:B | integral_element
            (subring_generated l (t INSERT IMAGE (h:A->B) (ring_carrier k)),
             l) I y} SUBSET w`
  MP_TAC THENL
   [X_GEN_TAC `w:B->bool` THEN REWRITE_TAC[curve_place] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(w:B->bool) subring_of l` ASSUME_TAC THENL
     [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    MATCH_MP_TAC VALUATION_SUBRING_INTEGRAL_ELEMENT THEN
    EXISTS_TAC `l:B ring` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(ISPECL
     [`subring_generated l (t INSERT IMAGE (h:A->B) (ring_carrier k))`;
      `l:B ring`; `I:B->B`] INTEGRAL_ELEMENT_OVER_SUBRING) THEN
    ASM_REWRITE_TAC[IMAGE_I] THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
    MATCH_MP_TAC SUBRING_GENERATED_MINIMAL THEN
    ASM_REWRITE_TAC[INSERT_SUBSET; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  ABBREV_TAC
   `S = {y:B | integral_element
            (subring_generated l (t INSERT IMAGE (h:A->B) (ring_carrier k)),
             l) I y}` THEN
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC DEDEKIND_VALUATION_SUBRINGS_EQ THEN
  MAP_EVERY EXISTS_TAC [`l:B ring`; `S:B->bool`] THEN
  SUBGOAL_THEN `(S:B->bool) SUBSET w1 /\ S SUBSET w2` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(CONJ_TAC THENL [ASM_SMT_TAC[curve_place]; ALL_TAC]) THEN
  X_GEN_TAC `x:B` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `integral_element
     (subring_generated l (t INSERT IMAGE (h:A->B) (ring_carrier k)),l) I x`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(x:B) IN S` THEN EXPAND_TAC "S" THEN
    REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:B) IN w1` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SMT_TAC[]);;

(* -------------------------------------------------------------------------- *)
(* X0_FUNCTION_FIELD_PLACE_EQ_OF_JQ_CLOSURE_NONUNITS: the same for the        *)
(* function field of X_0(N) over k with t = j or t = 1/j, when jq(q^N)        *)
(* is separable over k(j). The field-extension step is a local copy of        *)
(* X0_FUNCTION_FIELD_EXTENSION (FLT/modcurve_mazurff.ml).                     *)
(* -------------------------------------------------------------------------- *)
let X0_FUNCTION_FIELD_PLACE_EQ_OF_JQ_CLOSURE_NONUNITS = prove
 (`!(k:C ring) N t w1 w2.
        field k /\ ~(N = 0) /\
        separable_element
         (subfield_generated (laurent_field k)
           (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k)),
          laurent_field k) I (laurent_qexpand k N (modular_jq k)) /\
        (t = modular_jq k \/
         t = ring_inv (x0_function_field k N) (modular_jq k)) /\
        curve_place (k,x0_function_field k N) (laurent_const k) w1 /\
        curve_place (k,x0_function_field k N) (laurent_const k) w2 /\
        t IN w1 /\ t IN w2 /\
        (!x. integral_element
               (subring_generated (x0_function_field k N)
                 (t INSERT IMAGE (laurent_const k) (ring_carrier k)),
                x0_function_field k N) I x
             ==> (x IN w1 /\
                  (x = ring_0 (x0_function_field k N) \/
                   ~(ring_inv (x0_function_field k N) x IN w1)) <=>
                  x IN w2 /\
                  (x = ring_0 (x0_function_field k N) \/
                   ~(ring_inv (x0_function_field k N) x IN w2))))
        ==> w1 = w2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `field_extension (k,x0_function_field k N) (laurent_const (k:C ring))`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `k:C ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    ASM_SIMP_TAC[field_extension; x0_function_field; FIELD_SUBFIELD_GENERATED;
                 LAURENT_FIELD] THEN
    SUBGOAL_THEN
     `IMAGE (laurent_const k) (ring_carrier k) UNION
      {modular_jq k, laurent_qexpand k N (modular_jq (k:C ring))} SUBSET
      ring_carrier(laurent_field k)`
    (ASSUME_TAC o MATCH_MP SUBFIELD_GENERATED_SUBSET_CARRIER_SUBSET) THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_UNION; FORALL_IN_INSERT; FORALL_IN_IMAGE;
                  NOT_IN_EMPTY] THEN
      ASM_SIMP_TAC[LAURENT_CONST; LAURENT_QEXPAND; MODULAR_JQ];
      ALL_TAC] THEN
    REWRITE_TAC[ring_monomorphism] THEN CONJ_TAC THENL
     [UNDISCH_TAC
       `ring_homomorphism (k,laurent_field k) (laurent_const (k:C ring))` THEN
      REWRITE_TAC[ring_homomorphism; CONJUNCT2 SUBFIELD_GENERATED] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(ACCEPT_TAC o MATCH_MP
       (SET_RULE `(s:B->bool) UNION t SUBSET u ==> s SUBSET u`));
      MAP_EVERY X_GEN_TAC [`x:C`; `y:C`] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `!c:C. c IN ring_carrier k
              ==> laurent_coeff k (&0:int) (laurent_const k c) = c`
       (fun th -> ASM_SMT_TAC[th]) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `transcendental_over (k,x0_function_field k N) (laurent_const k)
                        (modular_jq (k:C ring))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[transcendental_over; MODULAR_JQ_IN_X0_FUNCTION_FIELD] THEN
    SUBGOAL_THEN
     `~algebraic_over (k,laurent_field k) (laurent_const k)
                      (modular_jq (k:C ring))`
    MP_TAC THENL
     [ASM_SMT_TAC[MODULAR_JQ_TRANSCENDENTAL; transcendental_over];
      ALL_TAC] THEN
    REWRITE_TAC[CONTRAPOS_THM] THEN DISCH_TAC THEN
    MATCH_MP_TAC ALGEBRAIC_FROM_SUBRING_GENERATED THEN
    EXISTS_TAC `ring_carrier(x0_function_field (k:C ring) N)` THEN
    REWRITE_TAC[x0_function_field; SUBRING_GENERATED_BY_SUBFIELD_GENERATED] THEN
    REWRITE_TAC[GSYM x0_function_field] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:C ring`; `N:num`]
    X0_FUNCTION_FIELD_FINITE_SEPARABLE_OVER_JQ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`k:C ring`; `x0_function_field (k:C ring) N`; `laurent_const (k:C ring)`;
    `t:((1->num)->C)#((1->num)->C)->bool`]
   CURVE_PLACE_EQ_OF_INTEGRAL_CLOSURE_NONUNITS) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN SUBST_ALL_TAC) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `field(x0_function_field (k:C ring) N)` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  ASM_SIMP_TAC[SUBFIELD_GENERATED_INSERT_INV;
               MODULAR_JQ_IN_X0_FUNCTION_FIELD] THEN
  MATCH_MP_TAC TWO_CHART_INV_TRANSCENDENTAL THEN
  ASM_SMT_TAC[field_extension; ring_monomorphism]);;

(* -------------------------------------------------------------------------- *)
(* MODULAR_FIBREMODEL_PLACE_EQ_OF_INF_CHART_NONUNITS: the same at the         *)
(* chart at infinity (1/j in both places, nonunits agreeing on the image     *)
(* of the infinite chart), with the same separability hypothesis.            *)
(* -------------------------------------------------------------------------- *)

prioritize_real();;
the_interface := fibremodelplaceeq_saved_interface;;
