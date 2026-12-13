(* ========================================================================= *)
(* Reduction of q-expansions modulo a residue map.                           *)
(* For a field l, a subring v of l and a ring homomorphism red from v to a   *)
(* field k: the Laurent series over l with all coefficients in v, the        *)
(* kernel of the coefficientwise reduction on a subring R of them, the       *)
(* localization of R at that kernel inside the Laurent field, the reduction  *)
(* of a fraction r/s as red r / red s, and the modular ring generated over   *)
(* v by j(q) and j(q^N) with its localization and reduction                  *)
(* map. The subring v is given with v subring_of l; the homomorphism red is  *)
(* ring_homomorphism(subring_generated l v,k) red; the coefficientwise       *)
(* reduction is laurent_coeffmap (l,k) red; a constant series is             *)
(* laurent_const l; j(q) is modular_jq l and j(q^N) is laurent_qexpand l N   *)
(* (modular_jq l).                                                           *)
(* ========================================================================= *)
(* Pruned for this repository: 18 of the 19 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Library/ringtheory.ml";;
type_invention_error := false;;
needs "Library/matroids.ml";;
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
needs "FLT/modcurve_jq.ml";;
type_invention_error := false;;
needs "FLT/modcurve_x0.ml";;
type_invention_error := true;;

let modcurve_charpred_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Definitions                                                               *)
(* ------------------------------------------------------------------------- *)

(* Laurent series over l with every coefficient in v.                        *)
let LAURENT_INTEGRAL_COEFFS = new_definition
 `laurent_integral_coeffs (l:B ring) (v:B->bool) =
    {x | x IN ring_carrier(laurent_field l) /\
         !n. laurent_coeff l n x IN v}`;;

(* The Laurent series f with f * s = r for some r, s in R, s outside the     *)
(* kernel.                                                                   *)
let LAURENT_LOCALIZED_AT_KER = new_definition
 `laurent_localized_at_ker (l:B ring,k:C ring) (red:B->C)
    (R:(((1->num)->B)#((1->num)->B)->bool)->bool) =
    {f | f IN ring_carrier(laurent_field l) /\
         ?r s. r IN R /\ s IN R /\
               ~(laurent_coeffmap (l,k) red s = ring_0(laurent_field k)) /\
               ring_mul (laurent_field l) f s = r}`;;

(* The reduction of f = r/s as red r / red s (a ring homomorphism,           *)
(* LAURENT_RED_LOC_HOMOMORPHISM).                                            *)
let LAURENT_RED_LOC = new_definition
 `laurent_red_loc (l:B ring,k:C ring) (red:B->C)
    (R:(((1->num)->B)#((1->num)->B)->bool)->bool) f =
    @y. ?r s. r IN R /\ s IN R /\
              ~(laurent_coeffmap (l,k) red s = ring_0(laurent_field k)) /\
              ring_mul (laurent_field l) f s = r /\
              y = ring_div (laurent_field k) (laurent_coeffmap (l,k) red r)
                    (laurent_coeffmap (l,k) red s)`;;

(* The subring of the Laurent field generated by the constants from v, j(q)  *)
(* and j(q^N).                                                               *)
let MODULAR_RING = new_definition
 `modular_ring (l:B ring) (v:B->bool) (N:num) =
    ring_carrier(subring_generated (laurent_field l)
      (IMAGE (laurent_const l) v UNION
       {modular_jq l, laurent_qexpand l N (modular_jq l)}))`;;

(* The localization of the modular ring at the kernel of the reduction.      *)
let MODULAR_LOCALIZED = new_definition
 `modular_localized (l:B ring,k:C ring) (v:B->bool) (red:B->C) (N:num) =
    laurent_localized_at_ker (l,k) red (modular_ring l v N)`;;

(* The reduction map on the localized modular ring.                          *)
let MODULAR_RED_LOC_HOM = new_definition
 `modular_red_loc_hom (l:B ring,k:C ring) (v:B->bool) (red:B->C) (N:num) =
    laurent_red_loc (l,k) red (modular_ring l v N)`;;

(* ------------------------------------------------------------------------- *)
(* Basic properties                                                          *)
(* ------------------------------------------------------------------------- *)

(* The integral Laurent series form a subring of the Laurent field.          *)
let LAURENT_INTEGRAL_COEFFS_SUBRING = prove
 (`!(l:B ring) v.
        field l /\ v subring_of l
        ==> laurent_integral_coeffs l v subring_of laurent_field l`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `l:B ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  REWRITE_TAC[subring_of; LAURENT_INTEGRAL_COEFFS; SUBSET; IN_ELIM_THM] THEN
  CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[RING_0] THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP RING_HOMOMORPHISM_0) THEN
    ASM_SIMP_TAC[RING_0] THEN GEN_TAC THEN COND_CASES_TAC THEN
    ASM_SMT_TAC[subring_of];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[RING_1] THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP RING_HOMOMORPHISM_1) THEN
    ASM_SIMP_TAC[RING_1] THEN GEN_TAC THEN COND_CASES_TAC THEN
    ASM_SMT_TAC[subring_of];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_NEG; LAURENT_COEFF_NEG] THEN
    ASM_SMT_TAC[subring_of];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_ADD; LAURENT_COEFF_ADD] THEN
    ASM_SMT_TAC[subring_of];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
   [`x:((1->num)->B)#((1->num)->B)->bool`;
    `y:((1->num)->B)#((1->num)->B)->bool`] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[RING_MUL] THEN
  MP_TAC(ISPECL [`l:B ring`; `x:((1->num)->B)#((1->num)->B)->bool`]
    LAURENT_COEFF_BOUNDED) THEN
  MP_TAC(ISPECL [`l:B ring`; `y:((1->num)->B)#((1->num)->B)->bool`]
    LAURENT_COEFF_BOUNDED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `b2:int`) THEN
  DISCH_THEN(X_CHOOSE_TAC `b1:int`) THEN
  MATCH_MP_TAC LAURENT_COEFF_MUL_SUBRING THEN
  EXISTS_TAC `num_of_int(abs b1 + abs b2)` THEN ASM_REWRITE_TAC[] THEN
  SIMP_TAC[INT_OF_NUM_OF_INT; INT_ARITH `&0 <= abs(b1:int) + abs b2`] THEN
  CONJ_TAC THEN X_GEN_TAC `j:int` THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_INT_ARITH_TAC);;

(* Coefficients of the reduction of an integral Laurent series.              *)
let LAURENT_COEFFMAP_INTEGRAL = prove
 (`!(l:B ring) (k:C ring) v (red:B->C) x.
        field l /\ field k /\ v subring_of l /\
        ring_homomorphism(subring_generated l v,k) red /\
        x IN laurent_integral_coeffs l v
        ==> laurent_coeffmap (l,k) red x IN ring_carrier(laurent_field k) /\
            !i. laurent_coeff k i (laurent_coeffmap (l,k) red x) =
                red(laurent_coeff l i x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LAURENT_INTEGRAL_COEFFS; IN_ELIM_THM] THEN
  STRIP_TAC THEN REWRITE_TAC[laurent_coeffmap] THEN
  MP_TAC(ISPECL [`l:B ring`; `x:((1->num)->B)#((1->num)->B)->bool`]
    LAURENT_COEFF_BOUNDED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `b:int`) THEN
  MP_TAC(ISPECL [`k:C ring`; `\i. (red:B->C)(laurent_coeff l i x)`;
                 `b:int`] LAURENT_OF) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [GEN_TAC THEN
    UNDISCH_TAC `ring_homomorphism(subring_generated l v,k) (red:B->C)` THEN
    REWRITE_TAC[ring_homomorphism] THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_MESON_TAC[];
    X_GEN_TAC `i:int` THEN DISCH_TAC THEN
    SUBGOAL_THEN `laurent_coeff l i x = ring_0 (l:B ring)` SUBST1_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
    REWRITE_TAC[SUBRING_GENERATED]]);;

(* A ring homomorphism on a subring X of r commutes with finite sums of      *)
(* elements of X (as RING_HOMOMORPHISM_SUBRING_GENERATED_SUM of              *)
(* FLT/curvegluedsurjw1.ml, whose closure is not needed here).               *)
let RING_HOMOMORPHISM_SUBRING_SUM = prove
 (`!(r:A ring) (r':C ring) (f:A->C) X (S:K->bool) (g:K->A).
     X subring_of r /\ ring_homomorphism(subring_generated r X,r') f /\
     FINITE S /\ (!x. x IN S ==> g x IN X)
     ==> f (ring_sum r S g) = ring_sum r' S (\x. f (g x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`subring_generated r (X:A->bool)`; `r':C ring`; `f:A->C`]
    RING_HOMOMORPHISM_SUM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o ISPECL [`g:K->A`; `S:K->bool`]) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; RING_SUM_SUBRING_GENERATED;
               o_DEF] THEN
  SUBGOAL_THEN `{x | x IN S /\ (g:K->A) x IN X} = S` SUBST1_TAC THENL
   [ASM SET_TAC[]; REWRITE_TAC[]]);;

(* The reduction of a product of integral Laurent series.                    *)
let LAURENT_COEFFMAP_INTEGRAL_MUL = prove
 (`!(l:B ring) (k:C ring) v (red:B->C) z1 z2.
        field l /\ field k /\ v subring_of l /\
        ring_homomorphism(subring_generated l v,k) red /\
        z1 IN laurent_integral_coeffs l v /\
        z2 IN laurent_integral_coeffs l v
        ==> laurent_coeffmap (l,k) red (ring_mul (laurent_field l) z1 z2) =
            ring_mul (laurent_field k) (laurent_coeffmap (l,k) red z1)
                                       (laurent_coeffmap (l,k) red z2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_mul (laurent_field l) z1 z2 IN laurent_integral_coeffs (l:B ring) v`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[LAURENT_INTEGRAL_COEFFS_SUBRING; subring_of]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `k:C ring`; `v:B->bool`; `red:B->C`]
    LAURENT_COEFFMAP_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!x. x IN laurent_integral_coeffs l v
        ==> x IN ring_carrier(laurent_field l) /\
            !i. laurent_coeff (l:B ring) i x IN v`
  ASSUME_TAC THENL
   [REWRITE_TAC[LAURENT_INTEGRAL_COEFFS; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `red(ring_0 l) = ring_0 k /\
    (!a b. a IN v /\ b IN v
           ==> (red:B->C)(ring_mul l a b) = ring_mul k (red a) (red b))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_homomorphism(subring_generated l v,k) (red:B->C)` THEN
    REWRITE_TAC[ring_homomorphism] THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
    REWRITE_TAC[SUBRING_GENERATED] THEN MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC LAURENT_COEFF_EQ THEN EXISTS_TAC `k:C ring` THEN
  ASM_SIMP_TAC[RING_MUL] THEN X_GEN_TAC `i:int` THEN
  MP_TAC(ISPECL [`l:B ring`; `z1:((1->num)->B)#((1->num)->B)->bool`]
    LAURENT_COEFF_BOUNDED) THEN
  MP_TAC(ISPECL [`l:B ring`; `z2:((1->num)->B)#((1->num)->B)->bool`]
    LAURENT_COEFF_BOUNDED) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `b2:int`) THEN
  DISCH_THEN(X_CHOOSE_TAC `b1:int`) THEN
  SUBGOAL_THEN
   `!j. j < --(&(num_of_int(abs b1 + abs b2)))
        ==> laurent_coeff l j z1 = ring_0 (l:B ring) /\
            laurent_coeff l j z2 = ring_0 l`
  ASSUME_TAC THENL
   [SIMP_TAC[INT_OF_NUM_OF_INT; INT_ARITH `&0 <= abs(b1:int) + abs b2`] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `z1:((1->num)->B)#((1->num)->B)->bool`;
                 `z2:((1->num)->B)#((1->num)->B)->bool`;
                 `num_of_int(abs b1 + abs b2)`; `i:int`]
    LAURENT_COEFF_MUL) THEN
  MP_TAC(ISPECL [`k:C ring`; `laurent_coeffmap (l,k) (red:B->C) z1`;
                 `laurent_coeffmap (l,k) (red:B->C) z2`;
                 `num_of_int(abs b1 + abs b2)`; `i:int`]
    LAURENT_COEFF_MUL) THEN
  ASM_SIMP_TAC[] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `k:C ring`; `red:B->C`; `v:B->bool`;
    `{j:int | --(&(num_of_int(abs b1 + abs b2))) <= j /\
              j <= i + &(num_of_int(abs b1 + abs b2))}`;
    `\j. ring_mul (l:B ring) (laurent_coeff l j z1)
                             (laurent_coeff l (i - j) z2)`]
    RING_HOMOMORPHISM_SUBRING_SUM) THEN
  ASM_REWRITE_TAC[FINITE_INT_SEG] THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SMT_TAC[subring_of]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;

(* The coefficientwise reduction is a ring homomorphism on the integral      *)
(* Laurent series.                                                           *)
let LAURENT_COEFFMAP_INTEGRAL_HOMOMORPHISM = prove
 (`!(l:B ring) (k:C ring) v (red:B->C).
        field l /\ field k /\ v subring_of l /\
        ring_homomorphism(subring_generated l v,k) red
        ==> ring_homomorphism
             (subring_generated (laurent_field l)
                (laurent_integral_coeffs l v),laurent_field k)
             (laurent_coeffmap (l,k) red)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `laurent_integral_coeffs (l:B ring) v subring_of laurent_field l`
  ASSUME_TAC THENL [ASM_SIMP_TAC[LAURENT_INTEGRAL_COEFFS_SUBRING]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN laurent_integral_coeffs l v
        ==> x IN ring_carrier(laurent_field l) /\
            !i. laurent_coeff (l:B ring) i x IN v`
  ASSUME_TAC THENL
   [REWRITE_TAC[LAURENT_INTEGRAL_COEFFS; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!a. a IN v ==> (red:B->C) a IN ring_carrier k) /\
    red(ring_0 l) = ring_0 k /\ red(ring_1 l) = ring_1 k /\
    (!a. a IN v ==> red(ring_neg l a) = ring_neg k (red a)) /\
    (!a b. a IN v /\ b IN v
           ==> red(ring_add l a b) = ring_add k (red a) (red b)) /\
    (!a b. a IN v /\ b IN v
           ==> red(ring_mul l a b) = ring_mul k (red a) (red b))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_homomorphism(subring_generated l v,k) (red:B->C)` THEN
    REWRITE_TAC[ring_homomorphism] THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
    REWRITE_TAC[SUBRING_GENERATED; SUBSET; FORALL_IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN laurent_integral_coeffs l v
        ==> laurent_coeffmap (l,k) (red:B->C) x
            IN ring_carrier(laurent_field k) /\
            !i. laurent_coeff k i (laurent_coeffmap (l,k) red x) =
                red(laurent_coeff l i x)`
  ASSUME_TAC THENL [ASM_SMT_TAC[LAURENT_COEFFMAP_INTEGRAL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z w. z IN laurent_integral_coeffs l v /\
          w IN ring_carrier(laurent_field k) /\
          (!i. laurent_coeff k i w = (red:B->C)(laurent_coeff l i z))
          ==> laurent_coeffmap (l,k) red z = w`
  (LABEL_TAC "uniq") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC LAURENT_COEFF_EQ THEN
    EXISTS_TAC `k:C ring` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC `l:B ring` LAURENT_CONST) THEN
  MP_TAC(ISPEC `k:C ring` LAURENT_CONST) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[ring_homomorphism] THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
  REWRITE_TAC[SUBRING_GENERATED; SUBSET; FORALL_IN_IMAGE] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[LAURENT_COEFFMAP_INTEGRAL]; ALL_TAC] THEN
  CONJ_TAC THENL
   [USE_THEN "uniq" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_0; LRF_COEFF_0] THEN ASM_SMT_TAC[subring_of];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [USE_THEN "uniq" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_1; GSYM LAURENT_CONST_1] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[subring_of; LAURENT_CONST_1]; ALL_TAC] THEN
    GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN USE_THEN "uniq" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_NEG; LAURENT_COEFF_NEG; LAURENT_COEFFMAP_INTEGRAL] THEN
    ASM_SMT_TAC[subring_of];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN USE_THEN "uniq" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_ADD; LAURENT_COEFF_ADD; LAURENT_COEFFMAP_INTEGRAL] THEN
    ASM_SMT_TAC[subring_of];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN ASM_SMT_TAC[LAURENT_COEFFMAP_INTEGRAL_MUL]);;

(* ... and on every subring R of them.                                       *)
let LAURENT_COEFFMAP_SUBRING_HOMOMORPHISM = prove
 (`!(l:B ring) (k:C ring) v (red:B->C) R.
        field l /\ field k /\ v subring_of l /\
        ring_homomorphism(subring_generated l v,k) red /\
        R subring_of laurent_field l /\ R SUBSET laurent_integral_coeffs l v
        ==> ring_homomorphism
             (subring_generated (laurent_field l) R,laurent_field k)
             (laurent_coeffmap (l,k) red)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`laurent_coeffmap (l,k) (red:B->C)`;
    `subring_generated (laurent_field l)
       (laurent_integral_coeffs (l:B ring) v)`;
    `laurent_field (k:C ring)`;
    `R:(((1->num)->B)#((1->num)->B)->bool)->bool`]
   RING_HOMOMORPHISM_FROM_SUBRING_GENERATED) THEN
  ASM_SIMP_TAC[LAURENT_COEFFMAP_INTEGRAL_HOMOMORPHISM] THEN
  MP_TAC(ISPECL [`laurent_field (l:B ring)`;
                 `R:(((1->num)->B)#((1->num)->B)->bool)->bool`;
                 `laurent_integral_coeffs (l:B ring) v`]
    SUBRING_GENERATED_BY_SUBRING_GENERATED_IDEMPOT) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]);;

(* ------------------------------------------------------------------------- *)
(* Localization at the kernel                                                *)
(* ------------------------------------------------------------------------- *)

(* The localization at the kernel is a subring of the Laurent field.         *)
let LAURENT_LOCALIZED_AT_KER_SUBRING = prove
 (`!(l:B ring) (k:C ring) v (red:B->C) R.
        field l /\ field k /\ v subring_of l /\
        ring_homomorphism(subring_generated l v,k) red /\
        R subring_of laurent_field l /\ R SUBSET laurent_integral_coeffs l v
        ==> laurent_localized_at_ker (l,k) red R subring_of laurent_field l`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `k:C ring`; `v:B->bool`; `red:B->C`;
                 `R:(((1->num)->B)#((1->num)->B)->bool)->bool`]
    LAURENT_COEFFMAP_SUBRING_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[ring_homomorphism] THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
  REWRITE_TAC[SUBRING_GENERATED; SUBSET; FORALL_IN_IMAGE] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field(laurent_field (l:B ring)) /\ field(laurent_field (k:C ring))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[LAURENT_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN R ==> x IN ring_carrier(laurent_field (l:B ring))`
  ASSUME_TAC THENL [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  REWRITE_TAC[subring_of; LAURENT_LOCALIZED_AT_KER; SUBSET; IN_ELIM_THM] THEN
  CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[RING_0] THEN
    MAP_EVERY EXISTS_TAC [`ring_0 (laurent_field (l:B ring))`;
                          `ring_1 (laurent_field (l:B ring))`] THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_1; FIELD_NONTRIVIAL] THEN
    ASM_SMT_TAC[subring_of];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[RING_1] THEN
    MAP_EVERY EXISTS_TAC [`ring_1 (laurent_field (l:B ring))`;
                          `ring_1 (laurent_field (l:B ring))`] THEN
    ASM_SIMP_TAC[RING_MUL_LID; RING_1; FIELD_NONTRIVIAL] THEN
    ASM_SMT_TAC[subring_of];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:((1->num)->B)#((1->num)->B)->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `r1:((1->num)->B)#((1->num)->B)->bool`
       (X_CHOOSE_THEN `s1:((1->num)->B)#((1->num)->B)->bool`
         STRIP_ASSUME_TAC))) THEN
    ASM_SIMP_TAC[RING_NEG] THEN
    MAP_EVERY EXISTS_TAC [`ring_neg (laurent_field (l:B ring)) r1`;
                          `s1:((1->num)->B)#((1->num)->B)->bool`] THEN
    ASM_SIMP_TAC[RING_MUL_LNEG] THEN ASM_SMT_TAC[subring_of];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [
    MAP_EVERY X_GEN_TAC [`x:((1->num)->B)#((1->num)->B)->bool`;
                         `y:((1->num)->B)#((1->num)->B)->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `r1:((1->num)->B)#((1->num)->B)->bool`
         (X_CHOOSE_THEN `s1:((1->num)->B)#((1->num)->B)->bool`
           STRIP_ASSUME_TAC)))
     (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `r2:((1->num)->B)#((1->num)->B)->bool`
         (X_CHOOSE_THEN `s2:((1->num)->B)#((1->num)->B)->bool`
           STRIP_ASSUME_TAC)))) THEN
    ASM_SIMP_TAC[RING_ADD; RING_MUL] THEN
    SUBGOAL_THEN
     `ring_mul (laurent_field l) s1 s2 IN R /\
      ~(laurent_coeffmap (l,k) (red:B->C) (ring_mul (laurent_field l) s1 s2) =
        ring_0 (laurent_field k))`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN] THEN
      ASM_SMT_TAC[subring_of];
      ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
       [`ring_add (laurent_field l) (ring_mul (laurent_field l) r1 s2)
                  (ring_mul (laurent_field (l:B ring)) r2 s1)`;
        `ring_mul (laurent_field (l:B ring)) s1 s2`] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [ASM_SMT_TAC[subring_of]; ALL_TAC] THEN
      MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (RING_RULE
       `ring_mul (L:(((1->num)->B)#((1->num)->B)->bool) ring) x s1 = r1 /\
        ring_mul L y s2 = r2
        ==> ring_mul L (ring_add L x y) (ring_mul L s1 s2) =
            ring_add L (ring_mul L r1 s2) (ring_mul L r2 s1)`)) THEN
      ASM_SIMP_TAC[]
    ;
    MAP_EVERY X_GEN_TAC [`x:((1->num)->B)#((1->num)->B)->bool`;
                         `y:((1->num)->B)#((1->num)->B)->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `r1:((1->num)->B)#((1->num)->B)->bool`
         (X_CHOOSE_THEN `s1:((1->num)->B)#((1->num)->B)->bool`
           STRIP_ASSUME_TAC)))
     (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `r2:((1->num)->B)#((1->num)->B)->bool`
         (X_CHOOSE_THEN `s2:((1->num)->B)#((1->num)->B)->bool`
           STRIP_ASSUME_TAC)))) THEN
    ASM_SIMP_TAC[RING_ADD; RING_MUL] THEN
    SUBGOAL_THEN
     `ring_mul (laurent_field l) s1 s2 IN R /\
      ~(laurent_coeffmap (l,k) (red:B->C) (ring_mul (laurent_field l) s1 s2) =
        ring_0 (laurent_field k))`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN] THEN
      ASM_SMT_TAC[subring_of];
      ALL_TAC] THEN
      MAP_EVERY EXISTS_TAC
       [`ring_mul (laurent_field (l:B ring)) r1 r2`;
        `ring_mul (laurent_field (l:B ring)) s1 s2`] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [ASM_SMT_TAC[subring_of]; ALL_TAC] THEN
      MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (RING_RULE
       `ring_mul (L:(((1->num)->B)#((1->num)->B)->bool) ring) x s1 = r1 /\
        ring_mul L y s2 = r2
        ==> ring_mul L (ring_mul L x y) (ring_mul L s1 s2) =
            ring_mul L r1 r2`)) THEN
      ASM_SIMP_TAC[]
  ]);;

(* The reduction of f times red s is red r when f * s = r.                   *)
let LAURENT_RED_LOC_SPEC = prove
 (`!(l:B ring) (k:C ring) v (red:B->C) R f r s.
        field l /\ field k /\ v subring_of l /\
        ring_homomorphism(subring_generated l v,k) red /\
        R subring_of laurent_field l /\ R SUBSET laurent_integral_coeffs l v /\
        f IN laurent_localized_at_ker (l,k) red R /\
        r IN R /\ s IN R /\ ring_mul (laurent_field l) f s = r
        ==> ring_mul (laurent_field k) (laurent_red_loc (l,k) red R f)
                     (laurent_coeffmap (l,k) red s) =
            laurent_coeffmap (l,k) red r`,
  REPEAT STRIP_TAC THEN
  UNDISCH_TAC `f IN laurent_localized_at_ker (l,k) (red:B->C) R` THEN
  REWRITE_TAC[LAURENT_LOCALIZED_AT_KER; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `r0:((1->num)->B)#((1->num)->B)->bool`
     (X_CHOOSE_THEN `s0:((1->num)->B)#((1->num)->B)->bool`
       STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`l:B ring`; `k:C ring`; `v:B->bool`; `red:B->C`;
                 `R:(((1->num)->B)#((1->num)->B)->bool)->bool`]
    LAURENT_COEFFMAP_SUBRING_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[ring_homomorphism] THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
  REWRITE_TAC[SUBRING_GENERATED; SUBSET; FORALL_IN_IMAGE] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field(laurent_field (l:B ring)) /\ field(laurent_field (k:C ring))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[LAURENT_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN R ==> x IN ring_carrier(laurent_field (l:B ring))`
  ASSUME_TAC THENL [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?y. ?r s. r IN R /\ s IN R /\
              ~(laurent_coeffmap (l,k) (red:B->C) s =
                ring_0(laurent_field k)) /\
              ring_mul (laurent_field l) f s = r /\
              y = ring_div (laurent_field k) (laurent_coeffmap (l,k) red r)
                    (laurent_coeffmap (l,k) red s)`
  (MP_TAC o SELECT_RULE) THENL
   [EXISTS_TAC
     `ring_div (laurent_field k) (laurent_coeffmap (l,k) (red:B->C) r0)
               (laurent_coeffmap (l,k) red s0)` THEN
    MAP_EVERY EXISTS_TAC
     [`r0:((1->num)->B)#((1->num)->B)->bool`;
      `s0:((1->num)->B)#((1->num)->B)->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[LAURENT_RED_LOC] THEN
  DISCH_THEN(X_CHOOSE_THEN `r1:((1->num)->B)#((1->num)->B)->bool`
   (X_CHOOSE_THEN `s1:((1->num)->B)#((1->num)->B)->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         SUBST1_TAC)))))) THEN
  SUBGOAL_THEN
   `ring_mul (laurent_field k) (laurent_coeffmap (l,k) (red:B->C) r1)
             (laurent_coeffmap (l,k) red s) =
    ring_mul (laurent_field k) (laurent_coeffmap (l,k) red r)
             (laurent_coeffmap (l,k) red s1)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_mul (laurent_field (l:B ring)) r1 s =
      ring_mul (laurent_field l) r s1`
    MP_TAC THENL
     [MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (RING_RULE
       `ring_mul (L:(((1->num)->B)#((1->num)->B)->bool) ring) f s1 = r1 /\
        ring_mul L f s = r
        ==> ring_mul L r1 s = ring_mul L r s1`)) THEN
      ASM_SIMP_TAC[];
      DISCH_THEN(MP_TAC o AP_TERM `laurent_coeffmap (l,k) (red:B->C)`) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (laurent_field k) (laurent_coeffmap (l,k) (red:B->C) s1)
     (ring_inv (laurent_field k) (laurent_coeffmap (l,k) red s1)) =
    ring_1 (laurent_field k)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MUL_RINV THEN ASM_SIMP_TAC[FIELD_UNIT]; ALL_TAC] THEN
  REWRITE_TAC[ring_div] THEN
  MP_TAC(ISPECL
   [`laurent_field (k:C ring)`; `laurent_coeffmap (l,k) (red:B->C) r1`;
    `laurent_coeffmap (l,k) (red:B->C) s1`;
    `laurent_coeffmap (l,k) (red:B->C) s`;
    `laurent_coeffmap (l,k) (red:B->C) r`]
   (RING_RULE
    `!(L:X ring) a b c d.
       ring_mul L b (ring_inv L b) = ring_1 L /\
       ring_mul L a c = ring_mul L d b
       ==> ring_mul L (ring_mul L a (ring_inv L b)) c = d`)) THEN
  ASM_SIMP_TAC[RING_INV]);;

(* The reduction of f is the unique y with y * red s = red r for any         *)
(* representation f * s = r.                                                 *)
let LAURENT_RED_LOC_UNIQUE = prove
 (`!(l:B ring) (k:C ring) v (red:B->C) R f.
        field l /\ field k /\ v subring_of l /\
        ring_homomorphism(subring_generated l v,k) red /\
        R subring_of laurent_field l /\ R SUBSET laurent_integral_coeffs l v /\
        f IN laurent_localized_at_ker (l,k) red R
        ==> laurent_red_loc (l,k) red R f IN ring_carrier(laurent_field k) /\
            !r s y. r IN R /\ s IN R /\
                    ~(laurent_coeffmap (l,k) red s = ring_0(laurent_field k)) /\
                    ring_mul (laurent_field l) f s = r /\
                    y IN ring_carrier(laurent_field k) /\
                    ring_mul (laurent_field k) y
                             (laurent_coeffmap (l,k) red s) =
                    laurent_coeffmap (l,k) red r
                    ==> laurent_red_loc (l,k) red R f = y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `f IN laurent_localized_at_ker (l,k) (red:B->C) R` THEN
  REWRITE_TAC[LAURENT_LOCALIZED_AT_KER; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `r0:((1->num)->B)#((1->num)->B)->bool`
     (X_CHOOSE_THEN `s0:((1->num)->B)#((1->num)->B)->bool`
       STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`l:B ring`; `k:C ring`; `v:B->bool`; `red:B->C`;
                 `R:(((1->num)->B)#((1->num)->B)->bool)->bool`]
    LAURENT_COEFFMAP_SUBRING_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[ring_homomorphism] THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
  REWRITE_TAC[SUBRING_GENERATED; SUBSET; FORALL_IN_IMAGE] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field(laurent_field (l:B ring)) /\ field(laurent_field (k:C ring))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[LAURENT_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN R ==> x IN ring_carrier(laurent_field (l:B ring))`
  ASSUME_TAC THENL [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?y. ?r s. r IN R /\ s IN R /\
              ~(laurent_coeffmap (l,k) (red:B->C) s =
                ring_0(laurent_field k)) /\
              ring_mul (laurent_field l) f s = r /\
              y = ring_div (laurent_field k) (laurent_coeffmap (l,k) red r)
                    (laurent_coeffmap (l,k) red s)`
  (MP_TAC o SELECT_RULE) THENL
   [EXISTS_TAC
     `ring_div (laurent_field k) (laurent_coeffmap (l,k) (red:B->C) r0)
               (laurent_coeffmap (l,k) red s0)` THEN
    MAP_EVERY EXISTS_TAC
     [`r0:((1->num)->B)#((1->num)->B)->bool`;
      `s0:((1->num)->B)#((1->num)->B)->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[LAURENT_RED_LOC] THEN
  DISCH_THEN(X_CHOOSE_THEN `r1:((1->num)->B)#((1->num)->B)->bool`
   (X_CHOOSE_THEN `s1:((1->num)->B)#((1->num)->B)->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         SUBST1_TAC)))))) THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[RING_DIV]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
   [`r:((1->num)->B)#((1->num)->B)->bool`;
    `s:((1->num)->B)#((1->num)->B)->bool`;
    `y:((1->num)->C)#((1->num)->C)->bool`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_mul (laurent_field k) (laurent_coeffmap (l,k) (red:B->C) r1)
             (laurent_coeffmap (l,k) red s) =
    ring_mul (laurent_field k) (laurent_coeffmap (l,k) red r)
             (laurent_coeffmap (l,k) red s1)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_mul (laurent_field (l:B ring)) r1 s =
      ring_mul (laurent_field l) r s1`
    MP_TAC THENL
     [MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (RING_RULE
       `ring_mul (L:(((1->num)->B)#((1->num)->B)->bool) ring) f s1 = r1 /\
        ring_mul L f s = r
        ==> ring_mul L r1 s = ring_mul L r s1`)) THEN
      ASM_SIMP_TAC[];
      DISCH_THEN(MP_TAC o AP_TERM `laurent_coeffmap (l,k) (red:B->C)`) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (laurent_field k) (laurent_coeffmap (l,k) (red:B->C) s1)
     (ring_inv (laurent_field k) (laurent_coeffmap (l,k) red s1)) =
    ring_1 (laurent_field k) /\
    ring_mul (laurent_field k) (laurent_coeffmap (l,k) (red:B->C) s)
     (ring_inv (laurent_field k) (laurent_coeffmap (l,k) red s)) =
    ring_1 (laurent_field k)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_MUL_RINV THEN ASM_SIMP_TAC[FIELD_UNIT];
    ALL_TAC] THEN
  REWRITE_TAC[ring_div] THEN
  MP_TAC(ISPECL
   [`laurent_field (k:C ring)`; `laurent_coeffmap (l,k) (red:B->C) r1`;
    `laurent_coeffmap (l,k) (red:B->C) s1`;
    `laurent_coeffmap (l,k) (red:B->C) s`;
    `laurent_coeffmap (l,k) (red:B->C) r`;
    `y:((1->num)->C)#((1->num)->C)->bool`]
   (RING_RULE
    `!(L:X ring) a b c d y.
       ring_mul L b (ring_inv L b) = ring_1 L /\
       ring_mul L c (ring_inv L c) = ring_1 L /\
       ring_mul L a c = ring_mul L d b /\ ring_mul L y c = d
       ==> ring_mul L a (ring_inv L b) = y`)) THEN
  ASM_SIMP_TAC[RING_INV]);;

(* The reduction is a ring homomorphism on the localization.                 *)
let LAURENT_RED_LOC_HOMOMORPHISM = prove
 (`!(l:B ring) (k:C ring) v (red:B->C) R.
        field l /\ field k /\ v subring_of l /\
        ring_homomorphism(subring_generated l v,k) red /\
        R subring_of laurent_field l /\ R SUBSET laurent_integral_coeffs l v
        ==> ring_homomorphism
             (subring_generated (laurent_field l)
                (laurent_localized_at_ker (l,k) red R),laurent_field k)
             (laurent_red_loc (l,k) red R)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `k:C ring`; `v:B->bool`; `red:B->C`;
                 `R:(((1->num)->B)#((1->num)->B)->bool)->bool`]
    LAURENT_RED_LOC_UNIQUE) THEN
  MP_TAC(ISPECL [`l:B ring`; `k:C ring`; `v:B->bool`; `red:B->C`;
                 `R:(((1->num)->B)#((1->num)->B)->bool)->bool`]
    LAURENT_RED_LOC_SPEC) THEN
  MP_TAC(ISPECL [`l:B ring`; `k:C ring`; `v:B->bool`; `red:B->C`;
                 `R:(((1->num)->B)#((1->num)->B)->bool)->bool`]
    LAURENT_LOCALIZED_AT_KER_SUBRING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  DISCH_THEN(LABEL_TAC "U") THEN
  MP_TAC(ISPECL [`l:B ring`; `k:C ring`; `v:B->bool`; `red:B->C`;
                 `R:(((1->num)->B)#((1->num)->B)->bool)->bool`]
    LAURENT_COEFFMAP_SUBRING_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[ring_homomorphism] THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
  REWRITE_TAC[SUBRING_GENERATED; SUBSET; FORALL_IN_IMAGE] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field(laurent_field (l:B ring)) /\ field(laurent_field (k:C ring))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[LAURENT_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN R ==> x IN ring_carrier(laurent_field (l:B ring))`
  ASSUME_TAC THENL [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. f IN laurent_localized_at_ker (l,k) (red:B->C) R
        ==> f IN ring_carrier(laurent_field l) /\
            ?r s. r IN R /\ s IN R /\
                  ~(laurent_coeffmap (l,k) red s = ring_0(laurent_field k)) /\
                  ring_mul (laurent_field l) f s = r`
  (LABEL_TAC "M") THENL
   [REWRITE_TAC[LAURENT_LOCALIZED_AT_KER; IN_ELIM_THM]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [USE_THEN "U" (MP_TAC o SPEC `ring_0 (laurent_field (l:B ring))`) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[subring_of]; ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
    MAP_EVERY EXISTS_TAC [`ring_0 (laurent_field (l:B ring))`;
                          `ring_1 (laurent_field (l:B ring))`] THEN
    ASM_SIMP_TAC[RING_0; RING_1; RING_MUL_LZERO; FIELD_NONTRIVIAL] THEN
    ASM_SMT_TAC[subring_of];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [USE_THEN "U" (MP_TAC o SPEC `ring_1 (laurent_field (l:B ring))`) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[subring_of]; ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
    MAP_EVERY EXISTS_TAC [`ring_1 (laurent_field (l:B ring))`;
                          `ring_1 (laurent_field (l:B ring))`] THEN
    ASM_SIMP_TAC[RING_1; RING_MUL_LID; FIELD_NONTRIVIAL] THEN
    ASM_SMT_TAC[subring_of];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `f:((1->num)->B)#((1->num)->B)->bool` THEN DISCH_TAC THEN
    USE_THEN "M" (MP_TAC o SPEC `f:((1->num)->B)#((1->num)->B)->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `r:((1->num)->B)#((1->num)->B)->bool`
       (X_CHOOSE_THEN `s:((1->num)->B)#((1->num)->B)->bool`
         STRIP_ASSUME_TAC))) THEN
    USE_THEN "U" (MP_TAC o SPEC
      `ring_neg (laurent_field (l:B ring)) f`) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[subring_of]; ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
    MAP_EVERY EXISTS_TAC [`ring_neg (laurent_field (l:B ring)) r`;
                          `s:((1->num)->B)#((1->num)->B)->bool`] THEN
    ASM_SIMP_TAC[RING_NEG; RING_MUL_LNEG] THEN ASM_SMT_TAC[subring_of];
    ALL_TAC] THEN
  CONJ_TAC THEN
  MAP_EVERY X_GEN_TAC [`f:((1->num)->B)#((1->num)->B)->bool`;
                       `g:((1->num)->B)#((1->num)->B)->bool`] THEN
  STRIP_TAC THEN
  USE_THEN "M" (MP_TAC o SPEC `f:((1->num)->B)#((1->num)->B)->bool`) THEN
  (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `r:((1->num)->B)#((1->num)->B)->bool`
     (X_CHOOSE_THEN `s:((1->num)->B)#((1->num)->B)->bool`
       STRIP_ASSUME_TAC))) THEN
  USE_THEN "M" (MP_TAC o SPEC `g:((1->num)->B)#((1->num)->B)->bool`) THEN
  (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `u:((1->num)->B)#((1->num)->B)->bool`
     (X_CHOOSE_THEN `t:((1->num)->B)#((1->num)->B)->bool`
       STRIP_ASSUME_TAC))) THEN
  (SUBGOAL_THEN
   `ring_mul (laurent_field l) s t IN R /\
    laurent_coeffmap (l,k) (red:B->C) (ring_mul (laurent_field l) s t) =
    ring_mul (laurent_field k) (laurent_coeffmap (l,k) red s)
                               (laurent_coeffmap (l,k) red t) /\
    ~(laurent_coeffmap (l,k) (red:B->C) (ring_mul (laurent_field l) s t) =
      ring_0 (laurent_field k)) /\
    ring_mul (laurent_field k) (laurent_red_loc (l,k) red R f)
             (laurent_coeffmap (l,k) red s) = laurent_coeffmap (l,k) red r /\
    ring_mul (laurent_field k) (laurent_red_loc (l,k) red R g)
             (laurent_coeffmap (l,k) red t) = laurent_coeffmap (l,k) red u /\
    laurent_red_loc (l,k) red R f IN ring_carrier(laurent_field k) /\
    laurent_red_loc (l,k) red R g IN ring_carrier(laurent_field k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN] THEN
    ASM_SMT_TAC[subring_of];
    ALL_TAC]) THENL
   [USE_THEN "U" (MP_TAC o SPEC `ring_add (laurent_field (l:B ring)) f g`) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[subring_of]; ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
    MAP_EVERY EXISTS_TAC
     [`ring_add (laurent_field l) (ring_mul (laurent_field l) r t)
                (ring_mul (laurent_field (l:B ring)) u s)`;
      `ring_mul (laurent_field (l:B ring)) s t`] THEN
    ASM_SIMP_TAC[RING_ADD; RING_MUL] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[subring_of]; ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (RING_RULE
       `ring_mul (L:(((1->num)->B)#((1->num)->B)->bool) ring) f s = r /\
        ring_mul L g t = u
        ==> ring_mul L (ring_add L f g) (ring_mul L s t) =
            ring_add L (ring_mul L r t) (ring_mul L u s)`)) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul (laurent_field (l:B ring)) r t IN R /\
                  ring_mul (laurent_field l) u s IN R`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[subring_of]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (RING_RULE
     `ring_mul (L:(((1->num)->C)#((1->num)->C)->bool) ring) a s = r /\
      ring_mul L b t = u
      ==> ring_mul L (ring_add L a b) (ring_mul L s t) =
          ring_add L (ring_mul L r t) (ring_mul L u s)`)) THEN
    ASM_SIMP_TAC[];
    USE_THEN "U" (MP_TAC o SPEC `ring_mul (laurent_field (l:B ring)) f g`) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[subring_of]; ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
    MAP_EVERY EXISTS_TAC
     [`ring_mul (laurent_field (l:B ring)) r u`;
      `ring_mul (laurent_field (l:B ring)) s t`] THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[subring_of]; ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (RING_RULE
       `ring_mul (L:(((1->num)->B)#((1->num)->B)->bool) ring) f s = r /\
        ring_mul L g t = u
        ==> ring_mul L (ring_mul L f g) (ring_mul L s t) =
            ring_mul L r u`)) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (RING_RULE
     `ring_mul (L:(((1->num)->C)#((1->num)->C)->bool) ring) a s = r /\
      ring_mul L b t = u
      ==> ring_mul L (ring_mul L a b) (ring_mul L s t) = ring_mul L r u`)) THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The modular ring                                                          *)
(* ------------------------------------------------------------------------- *)

(* The modular ring lies in the integral Laurent series.                     *)
let MODULAR_RING_SUBSET_INTEGRAL_COEFFS = prove
 (`!(l:B ring) v N.
        field l /\ v subring_of l /\ ~(N = 0)
        ==> modular_ring l v N SUBSET laurent_integral_coeffs l v`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[MODULAR_RING] THEN
  MATCH_MP_TAC SUBRING_GENERATED_MINIMAL THEN
  ASM_SIMP_TAC[LAURENT_INTEGRAL_COEFFS_SUBRING] THEN
  MP_TAC(ISPEC `l:B ring` LAURENT_CONST) THEN
  MP_TAC(ISPEC `l:B ring` MODULAR_JQ) THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!i. laurent_coeff l i (modular_jq l) IN (v:B->bool)`
  ASSUME_TAC THENL
   [GEN_TAC THEN ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
    ASM_SMT_TAC[IN_SUBRING_INT; subring_of];
    ALL_TAC] THEN
  REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE; IN_INSERT; NOT_IN_EMPTY;
              LAURENT_INTEGRAL_COEFFS; IN_ELIM_THM] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `c:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(c:B) IN ring_carrier l` ASSUME_TAC THENL
     [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN GEN_TAC THEN COND_CASES_TAC THEN
    ASM_SMT_TAC[subring_of];
    ALL_TAC] THEN
  X_GEN_TAC `x:((1->num)->B)#((1->num)->B)->bool` THEN
  DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN
  ASM_SIMP_TAC[LAURENT_QEXPAND] THEN
  GEN_TAC THEN COND_CASES_TAC THEN ASM_SMT_TAC[subring_of]);;

(* On integral elements the reduction map of the localized modular ring is   *)
(* the coefficientwise reduction.                                            *)
let MODULAR_RED_LOC_HOM_EQ_COEFF_RED = prove
 (`!(l:B ring) (k:C ring) v (red:B->C) N f.
        field l /\ field k /\ v subring_of l /\
        ring_homomorphism(subring_generated l v,k) red /\ ~(N = 0) /\
        f IN modular_localized (l,k) v red N /\
        f IN laurent_integral_coeffs l v
        ==> modular_red_loc_hom (l,k) v red N f =
            laurent_coeffmap (l,k) red f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[MODULAR_RED_LOC_HOM; MODULAR_LOCALIZED] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `modular_ring (l:B ring) v N subring_of laurent_field l /\
    modular_ring l v N SUBSET laurent_integral_coeffs l v`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULAR_RING_SUBSET_INTEGRAL_COEFFS] THEN
    REWRITE_TAC[MODULAR_RING; SUBRING_SUBRING_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `k:C ring`; `v:B->bool`; `red:B->C`;
                 `modular_ring (l:B ring) v N`;
                 `f:((1->num)->B)#((1->num)->B)->bool`]
    LAURENT_RED_LOC_UNIQUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
  UNDISCH_TAC
   `f IN laurent_localized_at_ker (l,k) (red:B->C) (modular_ring l v N)` THEN
  REWRITE_TAC[LAURENT_LOCALIZED_AT_KER; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `r:((1->num)->B)#((1->num)->B)->bool`
     (X_CHOOSE_THEN `s:((1->num)->B)#((1->num)->B)->bool`
       STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC [`r:((1->num)->B)#((1->num)->B)->bool`;
                        `s:((1->num)->B)#((1->num)->B)->bool`] THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[LAURENT_COEFFMAP_INTEGRAL]; ALL_TAC] THEN
  EXPAND_TAC "r" THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC LAURENT_COEFFMAP_INTEGRAL_MUL THEN
  EXISTS_TAC `v:B->bool` THEN ASM_SMT_TAC[SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* Reduction of the modular ring                                             *)
(* ------------------------------------------------------------------------- *)

(* An integral Laurent series reduces to the Laurent series over k with the  *)
(* reduced coefficients.                                                     *)
let LAURENT_COEFFMAP_INTEGRAL_UNIQUE = prove
 (`!(l:B ring) (k:C ring) v (red:B->C) x w.
        field l /\ field k /\ v subring_of l /\
        ring_homomorphism(subring_generated l v,k) red /\
        x IN laurent_integral_coeffs l v /\
        w IN ring_carrier(laurent_field k) /\
        (!i. laurent_coeff k i w = red(laurent_coeff l i x))
        ==> laurent_coeffmap (l,k) red x = w`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LAURENT_COEFF_EQ THEN
  EXISTS_TAC `k:C ring` THEN
  MP_TAC(ISPECL [`l:B ring`; `k:C ring`; `v:B->bool`; `red:B->C`;
                 `x:((1->num)->B)#((1->num)->B)->bool`]
    LAURENT_COEFFMAP_INTEGRAL) THEN
  ASM_SIMP_TAC[]);;

(* The reduction of a constant from v.                                       *)
let LAURENT_COEFFMAP_INTEGRAL_CONST = prove
 (`!(l:B ring) (k:C ring) v (red:B->C) c.
        field l /\ field k /\ v subring_of l /\
        ring_homomorphism(subring_generated l v,k) red /\ c IN v
        ==> laurent_coeffmap (l,k) red (laurent_const l c) =
            laurent_const k (red c)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(red:B->C) c IN ring_carrier k /\ red(ring_0 l) = ring_0 k /\
                (c:B) IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_homomorphism(subring_generated l v,k) (red:B->C)` THEN
    REWRITE_TAC[ring_homomorphism] THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
    REWRITE_TAC[SUBRING_GENERATED; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[subring_of; SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPEC `l:B ring` LAURENT_CONST) THEN
  MP_TAC(ISPEC `k:C ring` LAURENT_CONST) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC LAURENT_COEFFMAP_INTEGRAL_UNIQUE THEN
  EXISTS_TAC `v:B->bool` THEN ASM_SIMP_TAC[] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[LAURENT_INTEGRAL_COEFFS; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[] THEN GEN_TAC THEN COND_CASES_TAC THEN
    ASM_SMT_TAC[subring_of];
    GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]]);;

(* The reduction of j(q) is j(q) over k.                                     *)
let MODULAR_JQ_COEFFMAP_INTEGRAL = prove
 (`!(l:B ring) (k:C ring) v (red:B->C).
        field l /\ field k /\ v subring_of l /\
        ring_homomorphism(subring_generated l v,k) red
        ==> laurent_coeffmap (l,k) red (modular_jq l) = modular_jq k`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `l:B ring` MODULAR_JQ) THEN
  MP_TAC(ISPEC `k:C ring` MODULAR_JQ) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC LAURENT_COEFFMAP_INTEGRAL_UNIQUE THEN
  EXISTS_TAC `v:B->bool` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[LAURENT_INTEGRAL_COEFFS; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[] THEN GEN_TAC THEN COND_CASES_TAC THEN
    ASM_SMT_TAC[IN_SUBRING_INT; subring_of];
    FIRST_ASSUM(fun th -> MP_TAC(MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th) THEN
                          MP_TAC(MATCH_MP RING_HOMOMORPHISM_0 th)) THEN
    REWRITE_TAC[RING_OF_INT_SUBRING_GENERATED; SUBRING_GENERATED] THEN
    REPEAT DISCH_TAC THEN GEN_TAC THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[]]);;

(* The reduction of j(q^N) is j(q^N) over k.                                 *)
let MODULAR_JQ_QEXPAND_COEFFMAP_INTEGRAL = prove
 (`!(l:B ring) (k:C ring) v (red:B->C) N.
        field l /\ field k /\ v subring_of l /\
        ring_homomorphism(subring_generated l v,k) red /\ ~(N = 0)
        ==> laurent_coeffmap (l,k) red (laurent_qexpand l N (modular_jq l)) =
            laurent_qexpand k N (modular_jq k)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `modular_jq (l:B ring) IN ring_carrier(laurent_field l) /\
    modular_jq (k:C ring) IN ring_carrier(laurent_field k) /\
    (!j. laurent_coeff l j (modular_jq l) IN v) /\
    red(ring_0 l) = ring_0 k`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULAR_JQ] THEN CONJ_TAC THENL
     [GEN_TAC THEN COND_CASES_TAC THEN
      ASM_SMT_TAC[IN_SUBRING_INT; subring_of];
      FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
      REWRITE_TAC[SUBRING_GENERATED]];
    ALL_TAC] THEN
  SUBGOAL_THEN `modular_jq (l:B ring) IN laurent_integral_coeffs l v`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[LAURENT_INTEGRAL_COEFFS; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. (red:B->C)(laurent_coeff l j (modular_jq l)) =
        laurent_coeff k j (modular_jq k)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `k:C ring`; `v:B->bool`; `red:B->C`;
                   `modular_jq (l:B ring)`] LAURENT_COEFFMAP_INTEGRAL) THEN
    MP_TAC(ISPECL [`l:B ring`; `k:C ring`; `v:B->bool`; `red:B->C`]
      MODULAR_JQ_COEFFMAP_INTEGRAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC LAURENT_COEFFMAP_INTEGRAL_UNIQUE THEN
  EXISTS_TAC `v:B->bool` THEN ASM_SIMP_TAC[LAURENT_QEXPAND] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[LAURENT_INTEGRAL_COEFFS; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[LAURENT_QEXPAND] THEN GEN_TAC THEN COND_CASES_TAC THEN
    ASM_SMT_TAC[subring_of];
    GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]]);;

(* The reduction maps the modular ring into the function field of X_0(N)     *)
(* over k.                                                                   *)
let MODULAR_RING_COEFFMAP_X0 = prove
 (`!(l:B ring) (k:C ring) v (red:B->C) N x.
        field l /\ field k /\ v subring_of l /\
        ring_homomorphism(subring_generated l v,k) red /\ ~(N = 0) /\
        x IN modular_ring l v N
        ==> laurent_coeffmap (l,k) red x
            IN ring_carrier(x0_function_field k N)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[MODULAR_RING] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!c. c IN v ==> (red:B->C) c IN ring_carrier k`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ring_homomorphism(subring_generated l v,k) (red:B->C)` THEN
    REWRITE_TAC[ring_homomorphism] THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `k:C ring`; `v:B->bool`; `red:B->C`]
    LAURENT_COEFFMAP_INTEGRAL_CONST) THEN
  MP_TAC(ISPECL [`l:B ring`; `k:C ring`; `v:B->bool`; `red:B->C`]
    MODULAR_JQ_COEFFMAP_INTEGRAL) THEN
  MP_TAC(ISPECL [`l:B ring`; `k:C ring`; `v:B->bool`; `red:B->C`; `N:num`]
    MODULAR_JQ_QEXPAND_COEFFMAP_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL
   [`subring_generated (laurent_field l)
      (IMAGE (laurent_const (l:B ring)) v UNION
       {modular_jq l, laurent_qexpand l N (modular_jq l)})`;
    `laurent_field (k:C ring)`; `laurent_coeffmap (l,k) (red:B->C)`;
    `IMAGE (laurent_const (l:B ring)) v UNION
     {modular_jq l, laurent_qexpand l N (modular_jq l)}`;
    `ring_carrier(x0_function_field (k:C ring) N)`]
   RING_HOMOMORPHISM_SUBRING_GENERATED_SUBSET) THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `k:C ring`; `v:B->bool`; `red:B->C`;
                   `modular_ring (l:B ring) v N`]
      LAURENT_COEFFMAP_SUBRING_HOMOMORPHISM) THEN
    ASM_SIMP_TAC[MODULAR_RING_SUBSET_INTEGRAL_COEFFS] THEN
    REWRITE_TAC[MODULAR_RING; SUBRING_SUBRING_GENERATED;
                SUBRING_GENERATED_BY_SUBRING_GENERATED];
    REWRITE_TAC[x0_function_field] THEN
    MATCH_MP_TAC SUBFIELD_IMP_SUBRING_OF THEN
    ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED; LAURENT_FIELD];
    MATCH_MP_TAC SUBRING_GENERATED_IDEMPOT THEN REWRITE_TAC[SUBSET_REFL];
    REWRITE_TAC[IN_UNION; IN_IMAGE; IN_INSERT; NOT_IN_EMPTY] THEN
    X_GEN_TAC `y:((1->num)->B)#((1->num)->B)->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    REWRITE_TAC[x0_function_field] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
    ASM_SIMP_TAC[] THEN
    ASM_SIMP_TAC[IN_UNION; IN_INSERT; IN_IMAGE; MODULAR_JQ; LAURENT_QEXPAND;
                 LAURENT_CONST] THEN
    ASM_MESON_TAC[]]);;

(* The reduction map of the localized modular ring takes values in the       *)
(* function field of X_0(N) over k (x0_function_field k N).                  *)
let MODULAR_RED_LOC_HOM_MEM = prove
 (`!(l:B ring) (k:C ring) v (red:B->C) N f.
        field l /\ field k /\ v subring_of l /\
        ring_homomorphism(subring_generated l v,k) red /\ ~(N = 0) /\
        f IN modular_localized (l,k) v red N
        ==> modular_red_loc_hom (l,k) v red N f
            IN ring_carrier(x0_function_field k N)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[MODULAR_RED_LOC_HOM; MODULAR_LOCALIZED] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `modular_ring (l:B ring) v N subring_of laurent_field l /\
    modular_ring l v N SUBSET laurent_integral_coeffs l v`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULAR_RING_SUBSET_INTEGRAL_COEFFS] THEN
    REWRITE_TAC[MODULAR_RING; SUBRING_SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?r s. r IN modular_ring l v N /\ s IN modular_ring l v N /\
          ~(laurent_coeffmap (l,k) (red:B->C) s = ring_0(laurent_field k)) /\
          ring_mul (laurent_field l) f s = r`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `f IN laurent_localized_at_ker (l,k) (red:B->C) (modular_ring l v N)` THEN
    REWRITE_TAC[LAURENT_LOCALIZED_AT_KER; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_coeffmap (l,k) (red:B->C) r IN ring_carrier(laurent_field k) /\
    laurent_coeffmap (l,k) (red:B->C) s IN ring_carrier(laurent_field k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[LAURENT_COEFFMAP_INTEGRAL; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_red_loc (l,k) (red:B->C) (modular_ring l v N) f =
    ring_div (laurent_field k) (laurent_coeffmap (l,k) red r)
             (laurent_coeffmap (l,k) red s)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `k:C ring`; `v:B->bool`; `red:B->C`;
                   `modular_ring (l:B ring) v N`;
                   `f:((1->num)->B)#((1->num)->B)->bool`]
      LAURENT_RED_LOC_UNIQUE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
    MAP_EVERY EXISTS_TAC [`r:((1->num)->B)#((1->num)->B)->bool`;
                          `s:((1->num)->B)#((1->num)->B)->bool`] THEN
    ASM_SIMP_TAC[RING_DIV] THEN REWRITE_TAC[ring_div] THEN
    MP_TAC(ISPECL
     [`laurent_field (k:C ring)`; `laurent_coeffmap (l,k) (red:B->C) r`;
      `laurent_coeffmap (l,k) (red:B->C) s`]
     (RING_RULE
      `!(L:X ring) a b.
         ring_mul L b (ring_inv L b) = ring_1 L
         ==> ring_mul L (ring_mul L a (ring_inv L b)) b = a`)) THEN
    ASM_SIMP_TAC[RING_INV; RING_MUL_RINV; FIELD_UNIT; LAURENT_FIELD];
    ALL_TAC] THEN
  MATCH_MP_TAC IN_SUBFIELD_DIV THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[x0_function_field] THEN
    ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED; LAURENT_FIELD];
    ASM_SMT_TAC[MODULAR_RING_COEFFMAP_X0];
    ASM_SMT_TAC[MODULAR_RING_COEFFMAP_X0]]);;

the_interface := modcurve_charpred_saved_interface;;
