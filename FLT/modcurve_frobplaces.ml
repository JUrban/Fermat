(* ========================================================================= *)
(* The arithmetic Frobenius of the function field x0_function_field k N of   *)
(* X_0(N) over a perfect field k of characteristic q: the semilinear pair    *)
(* arith_frob_c k q N acting by the coefficientwise q-th power on Laurent    *)
(* series in q and by the q-th power on k, and the induced map on places,    *)
(* which agrees with the place map frob_on_places_geom_level k q N w = {x |  *)
(* x(T^q) in w}, i.e. the pullback of w along the q-expansion x(T) |->       *)
(* x(T^q). The semilinear automorphisms of F over k are                      *)
(* curve_semilinear_group (k,F) (laurent_const                               *)
(* k) (pairs of the field map and the base map), the image g . w of a place  *)
(* is IMAGE (FST g) w, the function field is x0_function_field k N, a place  *)
(* w of F over k is curve_place (k,F) (laurent_const k) w.                   *)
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
needs "FLT/modcurve_jqcoeff.ml";;
needs "FLT/curvetransport.ml";;
needs "FLT/curveprincipal.ml";;
type_invention_error := true;;

let modcurve_frobplaces_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The arithmetic Frobenius and the Frobenius map on places                  *)
(* ------------------------------------------------------------------------- *)

(* The arithmetic Frobenius of x0_function_field k N: the coefficientwise    *)
(* q-th power on the function field (the identity off it) paired with the    *)
(* q-th power on k (the identity off it).                                    *)
let arith_frob_c = new_definition
 `arith_frob_c (k:A ring) (q:num) (N:num) =
        ((\x. if x IN ring_carrier(x0_function_field k N)
              then laurent_coeffmap (k,k) (\c. ring_pow k c q) x else x),
         (\c. if c IN ring_carrier k then ring_pow k c q else c))`;;

(* The Frobenius map on places of x0_function_field k N: w goes to the set   *)
(* of x whose q-expansion x(T^q) lies in w.                                  *)
let frob_on_places_geom_level = new_definition
 `frob_on_places_geom_level (k:A ring) (q:num) (N:num)
                            (w:(((1->num)->A)#((1->num)->A)->bool)->bool) =
        {x | x IN ring_carrier(x0_function_field k N) /\
             laurent_qexpand k q x IN w}`;;

(* A power x^n with n <> 0 of an element x of l lies in a place w of l iff x *)
(* does.                                                                     *)
let CURVE_PLACE_POW_MEM = prove
 (`!k l (h:A->B) w x n.
        curve_place (k,l) h w /\ x IN ring_carrier l /\ ~(n = 0)
        ==> (ring_pow l x n IN w <=> x IN w)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `x:B`]
    CURVE_PLACE_IN_IFF_ORD_NONNEG) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                 `ring_pow l (x:B) n`] CURVE_PLACE_IN_IFF_ORD_NONNEG) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `x:B`;
                 `n:num`] CURVE_ORD_POW) THEN
  ASM_SIMP_TAC[RING_POW] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`&0:int`; `curve_ord (l:B ring) w x`; `&n:int`]
    INT_LE_LMUL_EQ) THEN
  REWRITE_TAC[INT_MUL_RZERO; INT_OF_NUM_LT] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN ACCEPT_TAC]);;

(* Over a perfect field k of prime characteristic the coefficientwise        *)
(* Frobenius maps x0_function_field k N onto itself (it fixes j and its      *)
(* q-expansion j(T^N)).                                                      *)
let X0_FUNCTION_FIELD_COEFFMAP_FROBENIUS_IMAGE = prove
 (`!(k:A ring) N.
        perfect_field k /\ prime(ring_char k) /\ ~(N = 0)
        ==> IMAGE (laurent_coeffmap (k,k) (\c. ring_pow k c (ring_char k)))
                  (ring_carrier(x0_function_field k N)) =
            ring_carrier(x0_function_field k N)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[perfect_field]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(k,k) (\c:A. ring_pow k c (ring_char k))`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `k:A ring` RING_ENDOMORPHISM_FROBENIUS) THEN
    ASM_REWRITE_TAC[ring_endomorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (laurent_coeffmap (k,k) (\c:A. ring_pow k c (ring_char k)))
     (IMAGE (laurent_const k) (ring_carrier k) UNION
      {modular_jq k, laurent_qexpand k N (modular_jq k)}) =
    IMAGE (laurent_const k) (ring_carrier k) UNION
    {modular_jq k, laurent_qexpand k N (modular_jq k)}`
  ASSUME_TAC THENL
   [REWRITE_TAC[IMAGE_UNION; IMAGE_CLAUSES] THEN
    ASM_SIMP_TAC[MODULAR_JQ_COEFFMAP; MODULAR_JQ_COEFFMAP_QEXPAND] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_IMAGE] THEN
    X_GEN_TAC `z:((1->num)->A)#((1->num)->A)->bool` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `y:((1->num)->A)#((1->num)->A)->bool`
       (CONJUNCTS_THEN2 SUBST1_TAC (X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC))) THEN
      EXISTS_TAC `ring_pow k (c:A) (ring_char k)` THEN
      ASM_SIMP_TAC[LAURENT_COEFFMAP_CONST; RING_POW];
      DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
      UNDISCH_TAC `perfect_field(k:A ring)` THEN REWRITE_TAC[perfect_field] THEN
      ASM_SIMP_TAC[PRIME_IMP_NZ] THEN
      DISCH_THEN(MP_TAC o SPEC `c:A`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `laurent_const k (d:A)` THEN
      ASM_SIMP_TAC[LAURENT_COEFFMAP_CONST] THEN
      EXISTS_TAC `d:A` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[x0_function_field] THEN
  MP_TAC(ISPECL
   [`laurent_field (k:A ring)`; `laurent_field (k:A ring)`;
    `laurent_coeffmap (k,k) (\c:A. ring_pow k c (ring_char k))`;
    `IMAGE (laurent_const k) (ring_carrier k) UNION
     {modular_jq (k:A ring), laurent_qexpand k N (modular_jq k)}`]
   SUBFIELD_GENERATED_BY_MONOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; LAURENT_FIELD; ring_monomorphism;
                 RING_HOMOMORPHISM_LAURENT_COEFFMAP] THEN
    REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE; INSERT_SUBSET;
                EMPTY_SUBSET; IN_INSERT; NOT_IN_EMPTY] THEN
    ASM_SIMP_TAC[LAURENT_CONST; MODULAR_JQ; LAURENT_QEXPAND] THEN
    MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `\c:A. ring_pow k c (ring_char k)`]
      LAURENT_COEFFMAP_INJECTIVE) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(ACCEPT_TAC o SYM)]);;

(* The arithmetic Frobenius is a semilinear automorphism of                  *)
(* x0_function_field k N over k (local copies: RING_AUTOMORPHISM_RESTRICT of *)
(* FLT/localfield_galois.ml and                                              *)
(* RING_HOMOMORPHISM_INTO_SUBFIELD_GENERATED_EQ of                           *)
(* FLT/idelic_compositum.ml, both outside the closure).                      *)
let ARITH_FROB_C_SEMILINEAR =
  let RING_AUTOMORPHISM_RESTRICT = prove
   (`!r (f:A->A).
          ring_automorphism r f
          ==> (\x. if x IN ring_carrier r then f x else x) permutes
              ring_carrier r /\
              ring_automorphism r (\x. if x IN ring_carrier r then f x else x)`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
     [ALL_TAC;
      MATCH_MP_TAC RING_AUTOMORPHISM_EQ THEN EXISTS_TAC `f:A->A` THEN
      ASM_SIMP_TAC[]] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_automorphism]) THEN
    REWRITE_TAC[ring_isomorphism; ring_isomorphisms] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:A->A` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC PERMUTES_BIJECTIONS THEN
    EXISTS_TAC `\x. if x IN ring_carrier r then (g:A->A) x else x` THEN
    REWRITE_TAC[] THEN
    MAP_EVERY (fun t -> ASSUME_TAC(MATCH_MP
       (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER) (ASSUME t)))
     [`ring_homomorphism(r,r) (f:A->A)`; `ring_homomorphism(r,r) (g:A->A)`] THEN
    REPEAT CONJ_TAC THEN GEN_TAC THEN
    REPEAT(COND_CASES_TAC THEN ASM_SIMP_TAC[]) THEN ASM_MESON_TAC[]) in
  let RING_HOMOMORPHISM_INTO_SUBFIELD_GENERATED_EQ = prove
   (`!(f:A->B) r r' s.
          ring_homomorphism(r,subfield_generated r' s) f <=>
          ring_homomorphism(r,r') f /\
          IMAGE f (ring_carrier r) SUBSET
          ring_carrier(subfield_generated r' s)`,
    REPEAT GEN_TAC THEN
    ONCE_REWRITE_TAC[GSYM SUBRING_GENERATED_BY_SUBFIELD_GENERATED] THEN
    REWRITE_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ_GEN]) in
  prove
 (`!(k:A ring) q N.
        perfect_field k /\ prime q /\ ring_char k = q /\ ~(N = 0)
        ==> arith_frob_c k q N IN
            group_carrier(curve_semilinear_group (k,x0_function_field k N)
                                                 (laurent_const k))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[perfect_field]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_automorphism k (\c:A. ring_pow k c q)` ASSUME_TAC THENL
   [MP_TAC(ISPEC `k:A ring` PERFECT_FIELD_EQ_FROBENIUS_AUTOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(k,k) (\c:A. ring_pow k c q)`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `k:A ring` RING_ENDOMORPHISM_FROBENIUS) THEN
    ASM_REWRITE_TAC[ring_endomorphism];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`]
    X0_FUNCTION_FIELD_COEFFMAP_FROBENIUS_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(x0_function_field (k:A ring) N,x0_function_field k N)
      (laurent_coeffmap (k,k) (\c:A. ring_pow k c q))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`laurent_coeffmap (k,k) (\c:A. ring_pow k c q)`;
      `x0_function_field (k:A ring) N`; `laurent_field (k:A ring)`;
      `IMAGE (laurent_const k) (ring_carrier k) UNION
       {modular_jq (k:A ring), laurent_qexpand k N (modular_jq k)}`]
     RING_HOMOMORPHISM_INTO_SUBFIELD_GENERATED_EQ) THEN
    REWRITE_TAC[GSYM x0_function_field] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[SUBSET_REFL] THEN
    REWRITE_TAC[x0_function_field] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBFIELD_GENERATED THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_COEFFMAP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_automorphism (x0_function_field (k:A ring) N)
      (laurent_coeffmap (k,k) (\c:A. ring_pow k c q))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ring_automorphism; RING_ISOMORPHISM] THEN
    MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `\c:A. ring_pow k c q`]
      LAURENT_COEFFMAP_INJECTIVE) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`laurent_field (k:A ring)`;
      `IMAGE (laurent_const k) (ring_carrier k) UNION
       {modular_jq (k:A ring), laurent_qexpand k N (modular_jq k)}`]
     RING_CARRIER_SUBFIELD_GENERATED_SUBSET) THEN
    REWRITE_TAC[GSYM x0_function_field; SUBSET] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL [`k:A ring`; `\c:A. ring_pow k c q`]
    RING_AUTOMORPHISM_RESTRICT)) THEN
  MP_TAC(ISPECL [`x0_function_field (k:A ring) N`;
                 `laurent_coeffmap (k,k) (\c:A. ring_pow k c q)`]
    RING_AUTOMORPHISM_RESTRICT) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[IN_CURVE_SEMILINEAR_GROUP; arith_frob_c; FST; SND] THEN
  X_GEN_TAC `c:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `laurent_const k (c:A) IN ring_carrier(x0_function_field k N)`
  ASSUME_TAC THENL
   [REWRITE_TAC[x0_function_field] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
    ASM_SIMP_TAC[LAURENT_CONST; IN_UNION; IN_IMAGE] THEN
    DISJ1_TAC THEN EXISTS_TAC `c:A` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[LAURENT_COEFFMAP_CONST]);;

(* The image of a place w under the arithmetic Frobenius is the Frobenius    *)
(* map on places applied to w.                                               *)
let ARITH_FROB_C_SMUL_EQ_FROB_ON_PLACES = prove
 (`!(k:A ring) q N w.
        perfect_field k /\ prime q /\ ring_char k = q /\ ~(N = 0) /\
        curve_place (k,x0_function_field k N) (laurent_const k) w
        ==> IMAGE (FST(arith_frob_c k q N)) w =
            frob_on_places_geom_level k q N w`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[perfect_field]; ALL_TAC] THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(k,k) (\c:A. ring_pow k c q)`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `k:A ring` RING_ENDOMORPHISM_FROBENIUS) THEN
    ASM_REWRITE_TAC[ring_endomorphism];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`]
    X0_FUNCTION_FIELD_COEFFMAP_FROBENIUS_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_pow(x0_function_field (k:A ring) N) = ring_pow(laurent_field k)`
  ASSUME_TAC THENL
   [REWRITE_TAC[x0_function_field; RING_POW_SUBFIELD_GENERATED]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `x0_function_field (k:A ring) N`;
                 `laurent_const (k:A ring)`;
                 `w:(((1->num)->A)#((1->num)->A)->bool)->bool`]
    CURVE_PLACE_POW_MEM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  SUBGOAL_THEN
   `ring_carrier(x0_function_field (k:A ring) N) SUBSET
    ring_carrier(laurent_field k)`
  ASSUME_TAC THENL
   [REWRITE_TAC[x0_function_field; RING_CARRIER_SUBFIELD_GENERATED_SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `\c:A. ring_pow k c q`]
    RING_HOMOMORPHISM_LAURENT_COEFFMAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`] LAURENT_POW_CHAR_QEXPAND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`] LAURENT_QEXPAND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[arith_frob_c; frob_on_places_geom_level; FST] THEN
  MP_TAC(ISPECL
   [`ring_carrier(x0_function_field (k:A ring) N)`;
    `w:(((1->num)->A)#((1->num)->A)->bool)->bool`;
    `laurent_coeffmap (k,k) (\c:A. ring_pow k c q)`]
   (SET_RULE `!c w (f:B->B). w SUBSET c
                ==> IMAGE (\x. if x IN c then f x else x) w = IMAGE f w`)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ABBREV_TAC `frb = laurent_coeffmap (k,k) (\c:A. ring_pow k c q)` THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN
  X_GEN_TAC `x:((1->num)->A)#((1->num)->A)->bool` THEN
  REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `y:((1->num)->A)#((1->num)->A)->bool`
      STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN
     `(y:((1->num)->A)#((1->num)->A)->bool) IN
      ring_carrier(x0_function_field (k:A ring) N) /\
      y IN ring_carrier(laurent_field k)`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN
     `frb(y:((1->num)->A)#((1->num)->A)->bool) IN
      ring_carrier(x0_function_field (k:A ring) N)`
    ASSUME_TAC THENL [ASM_SMT_TAC[FUN_IN_IMAGE]; ALL_TAC] THEN
    SUBGOAL_THEN
     `frb(y:((1->num)->A)#((1->num)->A)->bool) IN
      ring_carrier(laurent_field (k:A ring))`
    ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `laurent_qexpand k q (frb(y:((1->num)->A)#((1->num)->A)->bool)) =
      ring_pow (laurent_field (k:A ring)) y q`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `\c:A. ring_pow k c q`]
        LAURENT_COEFFMAP_INJECTIVE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      MP_TAC(ISPECL
       [`laurent_field(k:A ring)`; `laurent_field(k:A ring)`;
        `frb:(((1->num)->A)#((1->num)->A)->bool)->
             (((1->num)->A)#((1->num)->A)->bool)`]
       RING_HOMOMORPHISM_POW) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th; RING_POW]);
      ASM_SMT_TAC[]];
    STRIP_TAC THEN
    SUBGOAL_THEN
     `(x:((1->num)->A)#((1->num)->A)->bool) IN
      IMAGE frb (ring_carrier(x0_function_field (k:A ring) N))`
    MP_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:((1->num)->A)#((1->num)->A)->bool`
      STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    EXISTS_TAC `y:((1->num)->A)#((1->num)->A)->bool` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(y:((1->num)->A)#((1->num)->A)->bool) IN
      ring_carrier(laurent_field (k:A ring)) /\
      frb y IN ring_carrier(laurent_field k)`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_pow (laurent_field (k:A ring))
        (y:((1->num)->A)#((1->num)->A)->bool) q =
      laurent_qexpand k q (frb y)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `\c:A. ring_pow k c q`]
        LAURENT_COEFFMAP_INJECTIVE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      MP_TAC(ISPECL
       [`laurent_field(k:A ring)`; `laurent_field(k:A ring)`;
        `frb:(((1->num)->A)#((1->num)->A)->bool)->
             (((1->num)->A)#((1->num)->A)->bool)`]
       RING_HOMOMORPHISM_POW) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th; RING_POW]);
      ASM_SMT_TAC[]]]);;

the_interface := modcurve_frobplaces_saved_interface;;
