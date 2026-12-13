(* ========================================================================= *)
(* Reductions of places of the modular curves in characteristic q. Lifting   *)
(* through the reduction of the modular ring; injectivity of the geometric   *)
(* Frobenius on places of X_0(N) over a field k of characteristic q; the two *)
(* reductions of a place W of level N q (the specialization sp of the        *)
(* restrictions of W along the two Hecke maps) and the strict types. A place *)
(* specialization is its map sp on places (sets of Laurent series), and a    *)
(* statement assumes only the laws it uses, as hypotheses; a place of the    *)
(* function field of X_0(N) over k is curve_place (k,x0_function_field k N)  *)
(* (laurent_const k); the restriction of a place along a Hecke map is        *)
(* spelled as a set; characteristic q is field k /\ prime q /\ ring_char k = *)
(* q.                                                                        *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Library/wo.ml";;
type_invention_error := false;;
needs "Library/card.ml";;
type_invention_error := false;;
needs "Library/matroids.ml";;
type_invention_error := false;;
needs "Library/binomial.ml";;
type_invention_error := false;;
needs "Library/iter.ml";;
type_invention_error := false;;
needs "Library/prime.ml";;
type_invention_error := false;;
needs "Library/pocklington.ml";;
type_invention_error := false;;
needs "Library/ringtheory.ml";;
type_invention_error := false;;
needs "Library/permutations.ml";;
type_invention_error := false;;
needs "Library/ring_det.ml";;
type_invention_error := false;;
needs "Library/fieldtheory.ml";;
type_invention_error := false;;
needs "Library/integer.ml";;
type_invention_error := false;;
needs "Library/isum.ml";;
type_invention_error := false;;
needs "Library/products.ml";;
type_invention_error := false;;
needs "Library/multiplicative.ml";;
type_invention_error := false;;
needs "Library/primitive.ml";;
type_invention_error := false;;
needs "Library/frag.ml";;
type_invention_error := false;;
needs "Library/grouptheory.ml";;
type_invention_error := false;;
needs "EC/misc.ml";;
type_invention_error := false;;
needs "EC/weierstrass.ml";;
type_invention_error := false;;
needs "Library/floor.ml";;
type_invention_error := false;;
needs "ANT/algmisc.ml";;
type_invention_error := false;;
needs "ANT/ufd.ml";;
type_invention_error := false;;
needs "ANT/integral.ml";;
type_invention_error := false;;
needs "ANT/integral_primes.ml";;
type_invention_error := false;;
needs "ANT/ideal_arith.ml";;
type_invention_error := false;;
needs "ANT/hensel.ml";;
type_invention_error := false;;
needs "ANT/dedekind.ml";;
type_invention_error := false;;
needs "ANT/dedekind_struct.ml";;
type_invention_error := false;;
needs "ANT/dedekind_local.ml";;
type_invention_error := false;;
needs "ANT/dedekind_valuation.ml";;
type_invention_error := false;;
needs "ANT/valuation_ring.ml";;
type_invention_error := false;;
needs "ANT/ideal_norm.ml";;
type_invention_error := false;;
needs "Library/ring_groups.ml";;
type_invention_error := false;;
needs "Library/symmetric_group.ml";;
type_invention_error := false;;
needs "Library/galois.ml";;
type_invention_error := false;;
needs "Library/finite_fields.ml";;
type_invention_error := false;;
needs "ANT/ideal_euler.ml";;
type_invention_error := false;;
needs "ANT/dedekind_absolute.ml";;
type_invention_error := false;;
needs "ANT/zlattice.ml";;
type_invention_error := false;;
needs "ANT/linear_forms.ml";;
type_invention_error := false;;
needs "ANT/hermite_inequality.ml";;
type_invention_error := false;;
needs "ANT/numfield.ml";;
type_invention_error := false;;
needs "ANT/dedekind_extension.ml";;
type_invention_error := false;;
needs "ANT/ring_of_integers.ml";;
type_invention_error := false;;
needs "ANT/norm_index.ml";;
type_invention_error := false;;
needs "ANT/classgroup.ml";;
type_invention_error := false;;
needs "ANT/nf_valuation.ml";;
type_invention_error := false;;
needs "ANT/classgroup_group.ml";;
type_invention_error := false;;
needs "ANT/fractional_ideals.ml";;
type_invention_error := false;;
needs "ANT/dedekind_criteria.ml";;
type_invention_error := false;;
needs "ANT/prime_split.ml";;
type_invention_error := false;;
needs "ANT/discriminant.ml";;
type_invention_error := false;;
needs "ANT/power_basis.ml";;
type_invention_error := false;;
needs "ANT/trace_form.ml";;
type_invention_error := false;;
needs "ANT/finite_field_trace.ml";;
type_invention_error := false;;
needs "ANT/ramification.ml";;
type_invention_error := false;;
needs "ANT/relative_split.ml";;
type_invention_error := false;;
needs "ANT/relative_degree.ml";;
type_invention_error := false;;
needs "ANT/integrality.ml";;
type_invention_error := false;;
needs "ANT/different.ml";;
type_invention_error := false;;
needs "ANT/dedekind_kummer.ml";;
type_invention_error := false;;
needs "ANT/power_basis_index.ml";;
type_invention_error := false;;
needs "ANT/different_extension.ml";;
type_invention_error := false;;
needs "ANT/different_exponent.ml";;
type_invention_error := false;;
needs "ANT/eisenstein.ml";;
type_invention_error := false;;
needs "ANT/quadratic.ml";;
type_invention_error := false;;
needs "ANT/quadratic_split.ml";;
type_invention_error := false;;
needs "ANT/splitting_types.ml";;
type_invention_error := false;;
needs "ANT/decomposition.ml";;
type_invention_error := false;;
needs "ANT/nf_decomposition.ml";;
type_invention_error := false;;
needs "ANT/decomposition_field.ml";;
type_invention_error := false;;
needs "ANT/conjugate_ideals.ml";;
type_invention_error := false;;
needs "ANT/quadratic_ideals.ml";;
type_invention_error := false;;
needs "ANT/split_primes.ml";;
type_invention_error := false;;
needs "ANT/ideal_norm_extension.ml";;
type_invention_error := false;;
needs "ANT/discriminant_extension.ml";;
type_invention_error := false;;
needs "ANT/class_group_maps.ml";;
type_invention_error := false;;
needs "ANT/s_integers.ml";;
type_invention_error := false;;
needs "ANT/unramified_outside.ml";;
type_invention_error := false;;
needs "ANT/valuation_residue.ml";;
type_invention_error := false;;
needs "ANT/fingen_group.ml";;
type_invention_error := false;;
needs "ANT/cyclotomic_poly.ml";;
type_invention_error := false;;
needs "ANT/cyclotomic_field.ml";;
type_invention_error := false;;
needs "ANT/cyclotomic_integers.ml";;
type_invention_error := false;;
needs "ANT/cyclotomic_split.ml";;
type_invention_error := false;;
needs "Library/modmul_group.ml";;
type_invention_error := false;;
needs "Library/cyclotomic.ml";;
type_invention_error := false;;
needs "ANT/cyclotomic_galois.ml";;
type_invention_error := false;;
needs "ANT/cyclotomic_frobenius.ml";;
type_invention_error := false;;
needs "ANT/cyclotomic_subfields.ml";;
type_invention_error := false;;
needs "ANT/cyclotomic_subfield_split.ml";;
type_invention_error := false;;
needs "Library/jacobi.ml";;
type_invention_error := false;;
needs "ANT/gauss_sum.ml";;
type_invention_error := false;;
needs "ANT/cyclotomic_quadratic_split.ml";;
type_invention_error := false;;
needs "Multivariate/misc.ml";;
type_invention_error := false;;
needs "Multivariate/metric.ml";;
type_invention_error := false;;
needs "Multivariate/homology.ml";;
type_invention_error := false;;
needs "Multivariate/vectors.ml";;
type_invention_error := false;;
needs "Multivariate/determinants.ml";;
type_invention_error := false;;
needs "Multivariate/topology.ml";;
type_invention_error := false;;
needs "Multivariate/convex.ml";;
type_invention_error := false;;
needs "Multivariate/paths.ml";;
type_invention_error := false;;
needs "Multivariate/polytope.ml";;
type_invention_error := false;;
needs "Multivariate/degree.ml";;
type_invention_error := false;;
needs "Multivariate/derivatives.ml";;
type_invention_error := false;;
needs "Multivariate/integration.ml";;
type_invention_error := false;;
needs "Multivariate/measure.ml";;
type_invention_error := false;;
needs "Multivariate/complex_algebra.ml";;
type_invention_error := false;;
needs "Multivariate/complexes.ml";;
type_invention_error := false;;
needs "Multivariate/canal.ml";;
type_invention_error := false;;
needs "Multivariate/transcendentals.ml";;
type_invention_error := false;;
needs "Multivariate/realanalysis.ml";;
type_invention_error := false;;
needs "Multivariate/moretop.ml";;
type_invention_error := false;;
needs "Multivariate/cauchy.ml";;
type_invention_error := false;;
needs "Multivariate/complex_ring.ml";;
type_invention_error := false;;
needs "Multivariate/complex_field.ml";;
type_invention_error := false;;
needs "ANT/complex_embeddings.ml";;
type_invention_error := false;;
needs "ANT/complex_conjugation.ml";;
type_invention_error := false;;
needs "ANT/cyclotomic_character.ml";;
type_invention_error := false;;
needs "ANT/sunits.ml";;
type_invention_error := false;;
needs "ANT/infinite_places.ml";;
type_invention_error := false;;
needs "ANT/minkowski_theory.ml";;
type_invention_error := false;;
needs "ANT/inertia_generators.ml";;
type_invention_error := false;;
needs "ANT/discriminant_compositum.ml";;
type_invention_error := false;;
needs "ANT/hermite.ml";;
type_invention_error := false;;
needs "ANT/unit_theorem.ml";;
type_invention_error := false;;
needs "ANT/regulator.ml";;
type_invention_error := false;;
needs "ANT/roots_of_unity.ml";;
type_invention_error := false;;
needs "ANT/quadratic_units.ml";;
type_invention_error := false;;
needs "ANT/stickelberger.ml";;
type_invention_error := false;;
needs "ANT/product_formula.ml";;
type_invention_error := false;;
needs "ANT/sunit_rank.ml";;
type_invention_error := false;;
needs "ANT/valuation_rank_one.ml";;
type_invention_error := false;;
needs "ANT/absolute_values.ml";;
type_invention_error := false;;
needs "ANT/places.ml";;
type_invention_error := false;;
needs "ANT/ramification_groups.ml";;
type_invention_error := false;;
needs "ANT/power_basis_extension.ml";;
type_invention_error := false;;
needs "ANT/hilbert_formula.ml";;
type_invention_error := false;;
needs "ANT/dedekind_zeta.ml";;
type_invention_error := false;;
needs "ANT/frobenius_density.ml";;
type_invention_error := false;;
needs "ANT/make.ml";;
type_invention_error := false;;
needs "Multivariate/profinite_groups.ml";;
type_invention_error := false;;
needs "Multivariate/infinite_galois.ml";;
type_invention_error := false;;
needs "Library/modules.ml";;
type_invention_error := false;;
needs "Library/matrix_groups.ml";;
type_invention_error := false;;
needs "Library/tensor.ml";;
type_invention_error := false;;
needs "Algebra/localization.ml";;
type_invention_error := false;;
needs "Algebra/algebras.ml";;
type_invention_error := false;;
needs "Algebra/primes.ml";;
type_invention_error := false;;
needs "Algebra/completion.ml";;
type_invention_error := false;;
needs "Library/vectorspaces.ml";;
type_invention_error := false;;
needs "Algebra/primary.ml";;
type_invention_error := false;;
needs "Algebra/artinian.ml";;
type_invention_error := false;;
needs "Algebra/kahler.ml";;
type_invention_error := false;;
needs "Library/group_cohomology.ml";;
type_invention_error := false;;
needs "Library/pidmodules.ml";;
type_invention_error := false;;
needs "Library/linear_algebra.ml";;
type_invention_error := false;;
needs "Library/representations.ml";;
type_invention_error := false;;
needs "Library/rational_field.ml";;
type_invention_error := false;;
needs "Elliptic/elliptic_base.ml";;
type_invention_error := false;;
needs "Elliptic/algebra.ml";;
type_invention_error := false;;
needs "Elliptic/ecgroup.ml";;
type_invention_error := false;;
needs "Elliptic/polytop.ml";;
type_invention_error := false;;
needs "Elliptic/ratheight.ml";;
type_invention_error := false;;
needs "Elliptic/echeight.ml";;
type_invention_error := false;;
needs "Elliptic/ecmorph.ml";;
type_invention_error := false;;
needs "Elliptic/hasse.ml";;
type_invention_error := false;;
needs "Elliptic/eccomp.ml";;
type_invention_error := false;;
needs "Elliptic/ecend.ml";;
type_invention_error := false;;
needs "Elliptic/qheight.ml";;
type_invention_error := false;;
needs "Elliptic/ecqheight.ml";;
type_invention_error := false;;
needs "Elliptic/canheight.ml";;
type_invention_error := false;;
needs "Elliptic/ectors.ml";;
type_invention_error := false;;
needs "Elliptic/ecweil.ml";;
type_invention_error := false;;
needs "Elliptic/ecdivisor.ml";;
type_invention_error := false;;
needs "Algebra/integral.ml";;
type_invention_error := false;;
needs "Algebra/nullstellensatz.ml";;
type_invention_error := false;;
needs "Algebra/dimension.ml";;
type_invention_error := false;;
needs "Permutation/morelist.ml";;
type_invention_error := false;;
needs "Permutation/permuted.ml";;
type_invention_error := false;;
needs "Algebra/regular.ml";;
type_invention_error := false;;
needs "Algebra/completelocal.ml";;
type_invention_error := false;;
needs "Algebra/dvr.ml";;
type_invention_error := false;;
needs "Algebra/flatness.ml";;
type_invention_error := false;;
needs "Multivariate/gamma.ml";;
type_invention_error := false;;
needs "Library/agm.ml";;
type_invention_error := false;;
needs "Examples/mangoldt.ml";;
type_invention_error := false;;
needs "100/dirichlet.ml";;
type_invention_error := false;;
needs "100/sqrt.ml";;
type_invention_error := false;;
needs "Multivariate/lpspaces.ml";;
type_invention_error := false;;
needs "100/fourier.ml";;
type_invention_error := false;;
needs "FLT/modcurve_jq.ml";;
type_invention_error := false;;
needs "FLT/modcurve_x0.ml";;
type_invention_error := false;;
needs "FLT/modcurve_phi.ml";;
type_invention_error := false;;
needs "FLT/curveplace.ml";;
type_invention_error := false;;
needs "FLT/jzerohecke.ml";;
type_invention_error := false;;
needs "FLT/modcurve_heckebar.ml";;
type_invention_error := false;;
needs "FLT/modcurve_jqcoeff.ml";;
type_invention_error := false;;
needs "FLT/curvetransport.ml";;
type_invention_error := false;;
needs "FLT/curveprincipal.ml";;
type_invention_error := false;;
needs "FLT/modcurve_frobplaces.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/modcurve_charpred.ml";;
type_invention_error := true;;

let modcurve_gluedata_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Lifting through the reduction of the modular ring                         *)
(* ------------------------------------------------------------------------- *)

(* When red maps v onto k, every element of the ring generated over k by the *)
(* constants, j(q) and j(q^N) is the reduction of an element of the modular  *)
(* ring.                                                                     *)
let MODULAR_RING_COEFFMAP_LIFT = prove
 (`!(l:B ring) (k:C ring) v (red:B->C) N a.
        field l /\ field k /\ v subring_of l /\
        ring_homomorphism(subring_generated l v,k) red /\
        IMAGE red v = ring_carrier k /\ ~(N = 0) /\
        a IN ring_carrier(subring_generated (laurent_field k)
              (IMAGE (laurent_const k) (ring_carrier k) UNION
               {modular_jq k, laurent_qexpand k N (modular_jq k)}))
        ==> ?r. r IN modular_ring l v N /\ laurent_coeffmap (l,k) red r = a`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `modular_ring (l:B ring) v N subring_of laurent_field l`
  ASSUME_TAC THENL
   [REWRITE_TAC[MODULAR_RING; SUBRING_SUBRING_GENERATED]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subring_generated (laurent_field l) (modular_ring (l:B ring) v N)`;
    `laurent_field (k:C ring)`; `laurent_coeffmap (l,k) (red:B->C)`;
    `ring_carrier(subring_generated (laurent_field l)
       (modular_ring (l:B ring) v N))`]
   SUBRING_OF_HOMOMORPHIC_IMAGE) THEN
  REWRITE_TAC[CARRIER_SUBRING_OF] THEN ANTS_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `k:C ring`; `v:B->bool`; `red:B->C`;
                   `modular_ring (l:B ring) v N`]
      LAURENT_COEFFMAP_SUBRING_HOMOMORPHISM) THEN
    ASM_SIMP_TAC[MODULAR_RING_SUBSET_INTEGRAL_COEFFS];
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN DISCH_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(subring_generated (laurent_field k)
      (IMAGE (laurent_const k) (ring_carrier k) UNION
       {modular_jq k, laurent_qexpand k N (modular_jq k)}))
    SUBSET IMAGE (laurent_coeffmap (l,k) (red:B->C)) (modular_ring l v N)`
  MP_TAC THENL
   [ALL_TAC; REWRITE_TAC[SUBSET; IN_IMAGE] THEN ASM_MESON_TAC[]] THEN
  MATCH_MP_TAC SUBRING_GENERATED_MINIMAL THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`l:B ring`; `k:C ring`; `v:B->bool`; `red:B->C`]
    LAURENT_COEFFMAP_INTEGRAL_CONST) THEN
  MP_TAC(ISPECL [`l:B ring`; `k:C ring`; `v:B->bool`; `red:B->C`]
    MODULAR_JQ_COEFFMAP_INTEGRAL) THEN
  MP_TAC(ISPECL [`l:B ring`; `k:C ring`; `v:B->bool`; `red:B->C`; `N:num`]
    MODULAR_JQ_QEXPAND_COEFFMAP_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  REWRITE_TAC[SUBSET; IN_UNION; IN_INSERT; NOT_IN_EMPTY] THEN
  X_GEN_TAC `z:((1->num)->C)#((1->num)->C)->bool` THEN
  REWRITE_TAC[IN_IMAGE] THEN STRIP_TAC THENL
   [SUBGOAL_THEN `(x:C) IN IMAGE (red:B->C) v` MP_TAC THENL
     [ASM_REWRITE_TAC[]; REWRITE_TAC[IN_IMAGE]] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:B` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `laurent_const (l:B ring) c` THEN ASM_SIMP_TAC[];
    EXISTS_TAC `modular_jq (l:B ring)` THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `laurent_qexpand (l:B ring) N (modular_jq l)` THEN
    ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[MODULAR_RING] THEN MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
  REWRITE_TAC[IN_UNION; IN_INSERT; IN_IMAGE] THEN
  ASM_SMT_TAC[SUBRING_OF_IMP_SUBSET; SUBSET; MODULAR_JQ; LAURENT_QEXPAND;
                LAURENT_CONST]);;

(* When red maps v onto k, every element of the function field of X_0(N)     *)
(* over k is the reduction of an element of the localized modular ring.      *)
let EXISTS_MODULAR_RED_LOC_HOM_EQ = prove
 (`!(l:B ring) (k:C ring) v (red:B->C) N y.
        field l /\ field k /\ v subring_of l /\
        ring_homomorphism(subring_generated l v,k) red /\
        IMAGE red v = ring_carrier k /\ ~(N = 0) /\
        y IN ring_carrier(x0_function_field k N)
        ==> ?f. f IN modular_localized (l,k) v red N /\
                modular_red_loc_hom (l,k) v red N f = y`,
  REPEAT STRIP_TAC THEN
  UNDISCH_TAC `y IN ring_carrier(x0_function_field (k:C ring) N)` THEN
  REWRITE_TAC[x0_function_field] THEN DISCH_TAC THEN
  SUBGOAL_THEN `field(laurent_field (l:B ring)) /\ field(laurent_field (k:C
    ring))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[LAURENT_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`laurent_field (k:C ring)`;
    `IMAGE (laurent_const k) (ring_carrier k) UNION
     {modular_jq k, laurent_qexpand k N (modular_jq (k:C ring))}`;
    `y:((1->num)->C)#((1->num)->C)->bool`]
   SUBFIELD_GENERATED_QUOTIENTS) THEN
  ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:((1->num)->C)#((1->num)->C)->bool`
   (X_CHOOSE_THEN `b:((1->num)->C)#((1->num)->C)->bool` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`l:B ring`; `k:C ring`; `v:B->bool`; `red:B->C`; `N:num`;
                 `a:((1->num)->C)#((1->num)->C)->bool`]
    MODULAR_RING_COEFFMAP_LIFT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:((1->num)->B)#((1->num)->B)->bool`
    STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`l:B ring`; `k:C ring`; `v:B->bool`; `red:B->C`; `N:num`;
                 `b:((1->num)->C)#((1->num)->C)->bool`]
    MODULAR_RING_COEFFMAP_LIFT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:((1->num)->B)#((1->num)->B)->bool`
    STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `modular_ring (l:B ring) v N subring_of laurent_field l /\
    modular_ring l v N SUBSET laurent_integral_coeffs l v`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULAR_RING_SUBSET_INTEGRAL_COEFFS] THEN
    REWRITE_TAC[MODULAR_RING; SUBRING_SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(r:((1->num)->B)#((1->num)->B)->bool) IN ring_carrier(laurent_field l) /\
    (s:((1->num)->B)#((1->num)->B)->bool) IN ring_carrier(laurent_field l)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(a:((1->num)->C)#((1->num)->C)->bool) IN ring_carrier(laurent_field k) /\
    (b:((1->num)->C)#((1->num)->C)->bool) IN ring_carrier(laurent_field k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_CARRIER_SUBRING_GENERATED_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_coeffmap (l,k) (red:B->C) (ring_0(laurent_field l)) =
    ring_0(laurent_field k)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `k:C ring`; `v:B->bool`; `red:B->C`;
                   `modular_ring (l:B ring) v N`]
      LAURENT_COEFFMAP_SUBRING_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
    REWRITE_TAC[SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~((s:((1->num)->B)#((1->num)->B)->bool) = ring_0(laurent_field l))`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_div (laurent_field l) r s IN ring_carrier(laurent_field (l:B ring)) /\
    ring_mul (laurent_field l) (ring_div (laurent_field l) r s) s = r`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[FIELD_DIV_RMUL; RING_DIV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_div (laurent_field l) r s IN
    laurent_localized_at_ker (l,k) (red:B->C) (modular_ring l v N)`
  ASSUME_TAC THENL
   [REWRITE_TAC[LAURENT_LOCALIZED_AT_KER; IN_ELIM_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `ring_div (laurent_field l) r s:((1->num)->B)#((1->num)->B)->bool`
  THEN ASM_REWRITE_TAC[MODULAR_LOCALIZED; MODULAR_RED_LOC_HOM] THEN
  MP_TAC(ISPECL [`l:B ring`; `k:C ring`; `v:B->bool`; `red:B->C`;
                 `modular_ring (l:B ring) v N`;
                 `ring_div (laurent_field l) r
                   s:((1->num)->B)#((1->num)->B)->bool`]
    LAURENT_RED_LOC_UNIQUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
  MAP_EVERY EXISTS_TAC
   [`r:((1->num)->B)#((1->num)->B)->bool`;
    `s:((1->num)->B)#((1->num)->B)->bool`] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_var(rand(concl th)) &&
    name_of(rand(concl th)) = "y")) THEN
  ASM_SIMP_TAC[FIELD_DIV_RMUL; RING_DIV]);;

(* ------------------------------------------------------------------------- *)
(* The geometric Frobenius on places                                         *)
(* ------------------------------------------------------------------------- *)

(* In characteristic q the q-expansion maps the function field of X_0(N)     *)
(* into itself.                                                              *)
let X0_FUNCTION_FIELD_QEXPAND_CHAR = prove
 (`!(k:A ring) q N x.
        field k /\ prime q /\ ring_char k = q /\ ~(N = 0) /\
        x IN ring_carrier(x0_function_field k N)
        ==> laurent_qexpand k q x IN ring_carrier(x0_function_field k N)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(laurent_field (k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[LAURENT_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(k,k) (\c:A. ring_pow k c q)` ASSUME_TAC THENL
   [MP_TAC(ISPEC `k:A ring` RING_ENDOMORPHISM_FROBENIUS) THEN
    ASM_REWRITE_TAC[ring_endomorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_monomorphism(laurent_field k,laurent_field k)
      (laurent_qexpand (k:A ring) q)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND; PRIME_IMP_NZ] THEN
    ASM_SMT_TAC[TRIVIAL_RING_10; field];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier(laurent_field k) /\
        laurent_coeffmap (k,k) (\c:A. ring_pow k c q) z = z
        ==> laurent_qexpand k q z = ring_pow (laurent_field k) z q`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `q:num`; `z:((1->num)->A)#((1->num)->A)->bool`]
      LAURENT_POW_CHAR_QEXPAND) THEN
    ASM_SIMP_TAC[LAURENT_COEFFMAP_QEXPAND; PRIME_IMP_NZ];
    ALL_TAC] THEN
  UNDISCH_TAC `x IN ring_carrier(x0_function_field (k:A ring) N)` THEN
  REWRITE_TAC[x0_function_field] THEN
  ABBREV_TAC
   `G = IMAGE (laurent_const k) (ring_carrier k) UNION
        {modular_jq (k:A ring), laurent_qexpand k N (modular_jq k)}` THEN
  SUBGOAL_THEN `G SUBSET ring_carrier(laurent_field (k:A ring))` ASSUME_TAC
    THENL
   [EXPAND_TAC "G" THEN
    REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE; INSERT_SUBSET;
                EMPTY_SUBSET; IN_INSERT; NOT_IN_EMPTY] THEN
    ASM_SIMP_TAC[LAURENT_CONST; MODULAR_JQ; LAURENT_QEXPAND];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`laurent_field (k:A ring)`; `laurent_field (k:A ring)`;
    `laurent_qexpand (k:A ring) q`;
      `G:(((1->num)->A)#((1->num)->A)->bool)->bool`]
   SUBFIELD_GENERATED_BY_MONOMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated (laurent_field k)
      (IMAGE (laurent_qexpand (k:A ring) q) G)) SUBSET
    ring_carrier(subfield_generated (laurent_field k) G)`
  MP_TAC THENL
   [ALL_TAC; ASM_REWRITE_TAC[] THEN SET_TAC[]] THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
  ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED] THEN
  SUBGOAL_THEN
   `!z. z IN G
        ==> z IN ring_carrier(subfield_generated (laurent_field k)
                (G:(((1->num)->A)#((1->num)->A)->bool)->bool))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  X_GEN_TAC `z:((1->num)->A)#((1->num)->A)->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `laurent_qexpand k q z = z \/
    laurent_qexpand k q z = ring_pow (laurent_field (k:A ring)) z q`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(z:((1->num)->A)#((1->num)->A)->bool) IN G` THEN
    EXPAND_TAC "G" THEN
    REWRITE_TAC[IN_UNION; IN_IMAGE; IN_INSERT; NOT_IN_EMPTY] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
     [DISJ1_TAC THEN ASM_SIMP_TAC[LAURENT_QEXPAND_CONST; PRIME_IMP_NZ];
      DISJ2_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[MODULAR_JQ; MODULAR_JQ_COEFFMAP];
      DISJ2_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[MODULAR_JQ; LAURENT_QEXPAND; MODULAR_JQ_COEFFMAP_QEXPAND]];
    ASM_SIMP_TAC[];
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`subfield_generated (laurent_field k)
        (G:(((1->num)->A)#((1->num)->A)->bool)->bool)`;
      `z:((1->num)->A)#((1->num)->A)->bool`; `q:num`] RING_POW) THEN
    ASM_SIMP_TAC[RING_POW_SUBFIELD_GENERATED]]);;

(* The geometric Frobenius on places keeps the property x^q IN w <=> x IN w. *)
let FROB_ON_PLACES_GEOM_LEVEL_POW_MEM = prove
 (`!(k:A ring) q N w.
        field k /\ prime q /\ ring_char k = q /\ ~(N = 0) /\
        (!x. x IN ring_carrier(x0_function_field k N)
             ==> (ring_pow (laurent_field k) x q IN w <=> x IN w))
        ==> frob_on_places_geom_level k q N w SUBSET
            ring_carrier(x0_function_field k N) /\
            !x. x IN ring_carrier(x0_function_field k N)
                ==> (ring_pow (laurent_field k) x q IN
                     frob_on_places_geom_level k q N w <=>
                     x IN frob_on_places_geom_level k q N w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[frob_on_places_geom_level; SUBSET; IN_ELIM_THM] THEN
  SIMP_TAC[] THEN X_GEN_TAC `x:((1->num)->A)#((1->num)->A)->bool` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_pow (laurent_field k) x q IN
    ring_carrier(x0_function_field (k:A ring) N)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`x0_function_field (k:A ring) N`;
                   `x:((1->num)->A)#((1->num)->A)->bool`; `q:num`] RING_POW)
                     THEN
    ASM_REWRITE_TAC[x0_function_field; RING_POW_SUBFIELD_GENERATED] THEN
    ASM_MESON_TAC[x0_function_field];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `x IN ring_carrier(laurent_field (k:A ring))` ASSUME_TAC THENL
   [ASM_SMT_TAC[x0_function_field; RING_CARRIER_SUBFIELD_GENERATED_SUBSET;
                  SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`] RING_HOMOMORPHISM_LAURENT_QEXPAND) THEN
  ASM_SIMP_TAC[PRIME_IMP_NZ] THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW th]) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  MATCH_MP_TAC X0_FUNCTION_FIELD_QEXPAND_CHAR THEN ASM_REWRITE_TAC[]);;

(* The geometric Frobenius is injective on subsets of the function field     *)
(* with that property.                                                       *)
let FROB_ON_PLACES_GEOM_LEVEL_INJECTIVE_POW = prove
 (`!(k:A ring) q N w w'.
        field k /\ prime q /\ ring_char k = q /\ ~(N = 0) /\
        w SUBSET ring_carrier(x0_function_field k N) /\
        w' SUBSET ring_carrier(x0_function_field k N) /\
        (!x. x IN ring_carrier(x0_function_field k N)
             ==> (ring_pow (laurent_field k) x q IN w <=> x IN w)) /\
        (!x. x IN ring_carrier(x0_function_field k N)
             ==> (ring_pow (laurent_field k) x q IN w' <=> x IN w')) /\
        frob_on_places_geom_level k q N w = frob_on_places_geom_level k q N w'
        ==> w = w'`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(k,k) (\c:A. ring_pow k c q)` ASSUME_TAC THENL
   [MP_TAC(ISPEC `k:A ring` RING_ENDOMORPHISM_FROBENIUS) THEN
    ASM_REWRITE_TAC[ring_endomorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN `field(laurent_field (k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[LAURENT_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier(x0_function_field k N)
        ==> laurent_coeffmap (k,k) (\c:A. ring_pow k c q) x IN
            ring_carrier(x0_function_field k N)`
  ASSUME_TAC THENL
   [REWRITE_TAC[x0_function_field] THEN
    MATCH_MP_TAC(SET_RULE
     `IMAGE (f:X->X) s SUBSET s ==> !x. x IN s ==> f x IN s`) THEN
    REWRITE_TAC[ETA_AX] THEN
    MP_TAC(ISPECL
     [`laurent_field (k:A ring)`; `laurent_field (k:A ring)`;
      `laurent_coeffmap (k,k) (\c:A. ring_pow k c q)`;
      `IMAGE (laurent_const k) (ring_carrier k) UNION
       {modular_jq (k:A ring), laurent_qexpand k N (modular_jq k)}`]
     SUBFIELD_GENERATED_BY_MONOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; ring_monomorphism;
                   RING_HOMOMORPHISM_LAURENT_COEFFMAP] THEN
      REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE; INSERT_SUBSET;
                  EMPTY_SUBSET; IN_INSERT; NOT_IN_EMPTY] THEN
      ASM_SIMP_TAC[LAURENT_CONST; MODULAR_JQ; LAURENT_QEXPAND] THEN
      MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `\c:A. ring_pow k c q`]
        LAURENT_COEFFMAP_INJECTIVE) THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_MONO THEN
    REWRITE_TAC[IMAGE_UNION; IMAGE_CLAUSES] THEN
    ASM_SIMP_TAC[MODULAR_JQ_COEFFMAP; MODULAR_JQ_COEFFMAP_QEXPAND] THEN
    REWRITE_TAC[UNION_SUBSET; SUBSET_REFL; SUBSET_UNION] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNION] THEN
    X_GEN_TAC `c:A` THEN DISCH_TAC THEN DISJ1_TAC THEN
    REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `ring_pow k (c:A) q` THEN
    ASM_SIMP_TAC[LAURENT_COEFFMAP_CONST; RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. (!x. x IN ring_carrier(x0_function_field k N)
             ==> (ring_pow (laurent_field k) x q IN u <=> x IN u))
        ==> !x. x IN ring_carrier(x0_function_field k N)
                ==> (x IN u <=>
                     laurent_coeffmap (k,k) (\c:A. ring_pow k c q) x IN
                     frob_on_places_geom_level k q N u)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[frob_on_places_geom_level; IN_ELIM_THM]
     THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `x IN ring_carrier(laurent_field (k:A ring))` ASSUME_TAC THENL
     [ASM_MESON_TAC[x0_function_field; RING_CARRIER_SUBFIELD_GENERATED_SUBSET;
                    SUBSET];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `q:num`; `x:((1->num)->A)#((1->num)->A)->bool`]
      LAURENT_POW_CHAR_QEXPAND) THEN
    ASM_SIMP_TAC[LAURENT_COEFFMAP_QEXPAND; PRIME_IMP_NZ] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN
  X_GEN_TAC `x:((1->num)->A)#((1->num)->A)->bool` THEN
  ASM_CASES_TAC `x IN ring_carrier(x0_function_field (k:A ring) N)` THENL
   [FIRST_ASSUM(fun th ->
      MP_TAC(SPEC `w:(((1->num)->A)#((1->num)->A)->bool)->bool` th) THEN
      MP_TAC(SPEC `w':(((1->num)->A)#((1->num)->A)->bool)->bool` th)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    ASM_SMT_TAC[];
    ASM_SMT_TAC[SUBSET]]);;

(* A place of the function field of X_0(N) has that property.                *)
let CURVE_PLACE_X0_POW_MEM = prove
 (`!(k:A ring) N w q.
        curve_place (k,x0_function_field k N) (laurent_const k) w /\ ~(q = 0)
        ==> w SUBSET ring_carrier(x0_function_field k N) /\
            !x. x IN ring_carrier(x0_function_field k N)
                ==> (ring_pow (laurent_field k) x q IN w <=> x IN w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONJ_TAC THENL [ASM_MESON_TAC[CURVE_PLACE_IMP]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `x0_function_field (k:A ring) N`;
                 `laurent_const (k:A ring)`;
                 `w:(((1->num)->A)#((1->num)->A)->bool)->bool`;
                 `x:((1->num)->A)#((1->num)->A)->bool`; `q:num`]
    CURVE_PLACE_POW_MEM) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[x0_function_field; RING_POW_SUBFIELD_GENERATED]);;

(* The geometric Frobenius is injective on places.                           *)
let FROB_ON_PLACES_GEOM_LEVEL_INJECTIVE = prove
 (`!(k:A ring) q N w w'.
        field k /\ prime q /\ ring_char k = q /\ ~(N = 0) /\
        curve_place (k,x0_function_field k N) (laurent_const k) w /\
        curve_place (k,x0_function_field k N) (laurent_const k) w' /\
        frob_on_places_geom_level k q N w = frob_on_places_geom_level k q N w'
        ==> w = w'`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(k,k) (\c:A. ring_pow k c q)` ASSUME_TAC THENL
   [MP_TAC(ISPEC `k:A ring` RING_ENDOMORPHISM_FROBENIUS) THEN
    ASM_REWRITE_TAC[ring_endomorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN `field(laurent_field (k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[LAURENT_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier(x0_function_field k N)
        ==> laurent_coeffmap (k,k) (\c:A. ring_pow k c q) x IN
            ring_carrier(x0_function_field k N)`
  ASSUME_TAC THENL
   [REWRITE_TAC[x0_function_field] THEN
    MATCH_MP_TAC(SET_RULE
     `IMAGE (f:X->X) s SUBSET s ==> !x. x IN s ==> f x IN s`) THEN
    REWRITE_TAC[ETA_AX] THEN
    MP_TAC(ISPECL
     [`laurent_field (k:A ring)`; `laurent_field (k:A ring)`;
      `laurent_coeffmap (k,k) (\c:A. ring_pow k c q)`;
      `IMAGE (laurent_const k) (ring_carrier k) UNION
       {modular_jq (k:A ring), laurent_qexpand k N (modular_jq k)}`]
     SUBFIELD_GENERATED_BY_MONOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; ring_monomorphism;
                   RING_HOMOMORPHISM_LAURENT_COEFFMAP] THEN
      REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE; INSERT_SUBSET;
                  EMPTY_SUBSET; IN_INSERT; NOT_IN_EMPTY] THEN
      ASM_SIMP_TAC[LAURENT_CONST; MODULAR_JQ; LAURENT_QEXPAND] THEN
      MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `\c:A. ring_pow k c q`]
        LAURENT_COEFFMAP_INJECTIVE) THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_MONO THEN
    REWRITE_TAC[IMAGE_UNION; IMAGE_CLAUSES] THEN
    ASM_SIMP_TAC[MODULAR_JQ_COEFFMAP; MODULAR_JQ_COEFFMAP_QEXPAND] THEN
    REWRITE_TAC[UNION_SUBSET; SUBSET_REFL; SUBSET_UNION] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNION] THEN
    X_GEN_TAC `c:A` THEN DISCH_TAC THEN DISJ1_TAC THEN
    REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `ring_pow k (c:A) q` THEN
    ASM_SIMP_TAC[LAURENT_COEFFMAP_CONST; RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. curve_place (k,x0_function_field k N) (laurent_const k) u
        ==> !x. x IN ring_carrier(x0_function_field k N)
                ==> (x IN u <=>
                     laurent_coeffmap (k,k) (\c:A. ring_pow k c q) x IN
                     frob_on_places_geom_level k q N u)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[frob_on_places_geom_level; IN_ELIM_THM]
     THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `x IN ring_carrier(laurent_field (k:A ring))` ASSUME_TAC THENL
     [ASM_SMT_TAC[x0_function_field; RING_CARRIER_SUBFIELD_GENERATED_SUBSET;
                    SUBSET];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `q:num`; `x:((1->num)->A)#((1->num)->A)->bool`]
      LAURENT_POW_CHAR_QEXPAND) THEN
    ASM_SIMP_TAC[LAURENT_COEFFMAP_QEXPAND; PRIME_IMP_NZ] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`k:A ring`; `x0_function_field (k:A ring) N`;
                   `laurent_const (k:A ring)`;
                     `u:(((1->num)->A)#((1->num)->A)->bool)->bool`;
                   `x:((1->num)->A)#((1->num)->A)->bool`; `q:num`]
      CURVE_PLACE_POW_MEM) THEN
    ASM_SIMP_TAC[PRIME_IMP_NZ; x0_function_field; RING_POW_SUBFIELD_GENERATED]
      THEN
    ASM_MESON_TAC[x0_function_field];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN
  X_GEN_TAC `x:((1->num)->A)#((1->num)->A)->bool` THEN
  ASM_CASES_TAC `x IN ring_carrier(x0_function_field (k:A ring) N)` THENL
   [ASM_SMT_TAC[]; ASM_SMT_TAC[CURVE_PLACE_IMP; SUBSET]]);;

(* ------------------------------------------------------------------------- *)
(* The two reductions of a place of level N q and the strict types           *)
(* ------------------------------------------------------------------------- *)

(* The first reduction: sp of the restriction of W along the first Hecke     *)
(* map.                                                                      *)
let place_spec_reduce_fst = new_definition
 `place_spec_reduce_fst (k0:B ring) (hq:real->B) (N:num) (q:num)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (W:(((1->num)->B)#((1->num)->B)->bool)->bool) =
  sp {x | x IN ring_carrier(modular_function_field_bar k0 hq N) /\
          hecke_alpha_bar k0 N q x IN W}`;;

(* The second reduction: sp of the restriction of W along the second Hecke   *)
(* map (the q-expansion).                                                    *)
let place_spec_reduce_snd = new_definition
 `place_spec_reduce_snd (k0:B ring) (hq:real->B) (N:num) (q:num)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (W:(((1->num)->B)#((1->num)->B)->bool)->bool) =
  sp {x | x IN ring_carrier(modular_function_field_bar k0 hq N) /\
          hecke_beta_bar k0 N q x IN W}`;;

(* Strict first type: Frobenius sends the first reduction to the second, and *)
(* the first is not fixed by the square of Frobenius.                        *)
let place_spec_strict_fst = new_definition
 `place_spec_strict_fst (k:A ring) (k0:B ring) (hq:real->B) N q sp W <=>
  frob_on_places_geom_level k q N (place_spec_reduce_fst k0 hq N q sp W) =
  place_spec_reduce_snd k0 hq N q sp W /\
  ~(frob_on_places_geom_level k q N
     (frob_on_places_geom_level k q N (place_spec_reduce_fst k0 hq N q sp W)) =
    place_spec_reduce_fst k0 hq N q sp W)`;;

(* Strict second type: the first reduction is Frobenius of the second, and   *)
(* the second is not fixed by the square of Frobenius.                       *)
let place_spec_strict_snd = new_definition
 `place_spec_strict_snd (k:A ring) (k0:B ring) (hq:real->B) N q sp W <=>
  place_spec_reduce_fst k0 hq N q sp W =
  frob_on_places_geom_level k q N (place_spec_reduce_snd k0 hq N q sp W) /\
  ~(frob_on_places_geom_level k q N
     (frob_on_places_geom_level k q N (place_spec_reduce_snd k0 hq N q sp W)) =
    place_spec_reduce_snd k0 hq N q sp W)`;;

(* For a place of strict second type the first reduction is not fixed by the *)
(* square of Frobenius.                                                      *)
let PLACE_SPEC_NOT_FIXED_REDUCE_FST_OF_STRICT_SND = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q sp W.
        field k /\ prime q /\ ring_char k = q /\ ~(N = 0) /\
        curve_place (k,x0_function_field k N) (laurent_const k)
         (place_spec_reduce_snd k0 hq N q sp W) /\
        place_spec_strict_snd k k0 hq N q sp W
        ==> ~(frob_on_places_geom_level k q N
               (frob_on_places_geom_level k q N
                 (place_spec_reduce_fst k0 hq N q sp W)) =
              place_spec_reduce_fst k0 hq N q sp W)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[place_spec_strict_snd] THEN
  ABBREV_TAC
   `s:(((1->num)->A)#((1->num)->A)->bool)->bool =
    place_spec_reduce_snd (k0:B ring) hq N q sp W` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  UNDISCH_TAC
   `~(frob_on_places_geom_level (k:A ring) q N
       (frob_on_places_geom_level k q N s) = s)` THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`;
                 `s:(((1->num)->A)#((1->num)->A)->bool)->bool`; `q:num`]
    CURVE_PLACE_X0_POW_MEM) THEN
  ASM_SIMP_TAC[PRIME_IMP_NZ] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`;
                 `s:(((1->num)->A)#((1->num)->A)->bool)->bool`]
    FROB_ON_PLACES_GEOM_LEVEL_POW_MEM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`;
                 `frob_on_places_geom_level (k:A ring) q N s`]
    FROB_ON_PLACES_GEOM_LEVEL_POW_MEM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC FROB_ON_PLACES_GEOM_LEVEL_INJECTIVE_POW THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `q:num`; `N:num`] THEN
  ASM_REWRITE_TAC[]);;

the_interface := modcurve_gluedata_saved_interface;;
