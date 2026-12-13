(* ========================================================================= *)
(* Places of the function field x0_function_field k 1 = k(j) of X_0(1) over  *)
(* a field k: the isomorphism of k(x) onto k(j) sending x to j, the place j  *)
(* = a and the place at infinity, and their characterization by the orders   *)
(* of j - a and of j. The general lemmas first transport places and orders   *)
(* of k(x) along any ring isomorphism of k(x) onto a field l; the main       *)
(* statements are their instances for l = k(j). A place w of F over k is     *)
(* curve_place (k,F) (laurent_const k) w, the order at a place is curve_ord, *)
(* the transport of a place along e is IMAGE e, k(x) is fraction_ring        *)
(* (poly_ring k (:1)) with the place x = a being ratfunc_place k (X - a) and *)
(* the place at infinity ratfunc_place_infty k, j is modular_jq k and k(j)   *)
(* is x0_function_field k 1.                                                 *)
(* ========================================================================= *)
(* Pruned for this repository: 4 of the 14 theorems of this file are kept.   *)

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

let modcurve_charlplace_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Places and orders transported along ring isomorphisms                     *)
(* ------------------------------------------------------------------------- *)

(* For a ring homomorphism g from k(x) to l with g(c) = h c on k and g(x) =  *)
(* t, x - c lies in k(x) and goes to t - h c.                                *)
let RATFUNC_ISOMORPHISM_X_SUB_C = prove
 (`!(k:A ring) (l:B ring) h g t c.
        field k /\
        ring_homomorphism (fraction_ring(poly_ring k (:1)),l) g /\
        (!a. a IN ring_carrier k
             ==> g((ring_fractionate (poly_ring k (:1))
                     {y | ring_regular (poly_ring k (:1)) y} o
                    poly_const k) a) = h a) /\
        g(ring_fractionate (poly_ring k (:1))
            {y | ring_regular (poly_ring k (:1)) y} (poly_var k one)) = t /\
        c IN ring_carrier k
        ==> ring_fractionate (poly_ring k (:1))
              {y | ring_regular (poly_ring k (:1)) y}
              (ring_sub (poly_ring k (:1)) (poly_var k one) (poly_const k c))
            IN ring_carrier(fraction_ring(poly_ring k (:1))) /\
            g(ring_fractionate (poly_ring k (:1))
               {y | ring_regular (poly_ring k (:1)) y}
               (ring_sub (poly_ring k (:1)) (poly_var k one)
                         (poly_const k c))) =
            ring_sub l t (h c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` RATFUNC_BASICS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `poly_var k one IN ring_carrier(poly_ring (k:A ring) (:1)) /\
                poly_const k (c:A) IN ring_carrier(poly_ring k (:1))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; POLY_VAR_UNIV]; ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_SUB]; ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    W(MP_TAC o PART_MATCH (lhand o rand) (MATCH_MP RING_HOMOMORPHISM_SUB th)
      o rand o lhand o snd)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand)
     (MATCH_MP RING_HOMOMORPHISM_SUB
       (ASSUME `ring_homomorphism (fraction_ring(poly_ring (k:A ring) (:1)),
                  l:B ring) g`)) o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `c:A`) THEN ASM_REWRITE_TAC[o_THM] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]);;

(* The order of t - h c at the image of the place x = a is 1 if c = a and 0  *)
(* otherwise.                                                                *)
let RATFUNC_ISOMORPHISM_ORD_POINT_SUB = prove
 (`!(k:A ring) (l:B ring) h g t a c.
        field k /\
        ring_isomorphism (fraction_ring(poly_ring k (:1)),l) g /\
        (!a. a IN ring_carrier k
             ==> g((ring_fractionate (poly_ring k (:1))
                     {y | ring_regular (poly_ring k (:1)) y} o
                    poly_const k) a) = h a) /\
        g(ring_fractionate (poly_ring k (:1))
            {y | ring_regular (poly_ring k (:1)) y} (poly_var k one)) = t /\
        a IN ring_carrier k /\ c IN ring_carrier k
        ==> curve_ord l
             (IMAGE g (ratfunc_place k
                        (ring_sub (poly_ring k (:1)) (poly_var k one)
                                  (poly_const k a))))
             (ring_sub l t (h c)) =
            if c = a then &1 else &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(l:B ring)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`fraction_ring(poly_ring (k:A ring) (:1))`; `l:B ring`]
      ISOMORPHIC_RING_FIELDNESS) THEN
    ASM_SIMP_TAC[RATFUNC_BASICS] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[isomorphic_ring] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `g':B->((1->num)->A)#((1->num)->A)->bool` o
    GEN_REWRITE_RULE I [ring_isomorphism]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_isomorphisms]) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `g:(((1->num)->A)#((1->num)->A)->bool)->B`; `t:B`; `c:A`]
    RATFUNC_ISOMORPHISM_X_SUB_C) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
  SUBGOAL_THEN
   `curve_place (k,fraction_ring(poly_ring k (:1)))
     (ring_fractionate (poly_ring k (:1))
        {y | ring_regular (poly_ring k (:1)) y} o poly_const k)
     (ratfunc_place k
       (ring_sub (poly_ring k (:1)) (poly_var k one) (poly_const k (a:A))))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_PLACE_RATFUNC_PLACE THEN
    ASM_REWRITE_TAC[POLY_RING_CLAUSES] THEN
    MATCH_MP_TAC RING_IRREDUCIBLE_X_MINUS_A THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `fraction_ring(poly_ring (k:A ring) (:1))`; `l:B ring`;
    `ring_fractionate (poly_ring (k:A ring) (:1))
       {y | ring_regular (poly_ring k (:1)) y} o poly_const k`;
    `g:(((1->num)->A)#((1->num)->A)->bool)->B`;
    `g':B->((1->num)->A)#((1->num)->A)->bool`;
    `ratfunc_place k
      (ring_sub (poly_ring k (:1)) (poly_var k one) (poly_const k (a:A)))`;
    `ring_fractionate (poly_ring k (:1))
      {y | ring_regular (poly_ring k (:1)) y}
      (ring_sub (poly_ring k (:1)) (poly_var k one) (poly_const k (c:A)))`]
   CURVE_ORD_ISOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[RATFUNC_ORD_X_SUB_C; DEST_FRAG_SUB; DEST_FRAG_OF] THEN
  ASM_SIMP_TAC[RATFUNC_PLACE_POINT_EQ; RATFUNC_PLACE_POINT_NE_INFTY] THEN
  REWRITE_TAC[INT_SUB_RZERO] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The function field of X_0(1): k(j) and its places                         *)
(* ------------------------------------------------------------------------- *)

(* The k-isomorphism of k(x) onto k(j) = x0_function_field k 1 sending x to  *)
(* j: such an isomorphism exists since j is transcendental                   *)
(* (RATFUNC_SUBFIELD_ISOMORPHISM, MODULAR_JQ_TRANSCENDENTAL) and it is       *)
(* unique, so the choice is harmless.                                        *)
let ratfunc_equiv_char_l_one_c = new_definition
 `ratfunc_equiv_char_l_one_c (k:A ring) =
        @g. ring_isomorphism
             (fraction_ring(poly_ring k (:1)),x0_function_field k 1) g /\
            (!c. c IN ring_carrier k
                 ==> g((ring_fractionate (poly_ring k (:1))
                         {y | ring_regular (poly_ring k (:1)) y} o
                        poly_const k) c) = laurent_const k c) /\
            g(ring_fractionate (poly_ring k (:1))
                {y | ring_regular (poly_ring k (:1)) y}
                (poly_var k one)) = modular_jq k`;;

(* Places of k(x) to places of k(j): the image under the isomorphism.        *)
let char_l_geom_place_equiv = new_definition
 `char_l_geom_place_equiv (k:A ring)
                          (w:(((1->num)->A)#((1->num)->A)->bool)->bool) =
        IMAGE (ratfunc_equiv_char_l_one_c k) w`;;

(* The place j = a of k(j), image of the place x = a of k(x).                *)
let char_l_geom_place_of_point = new_definition
 `char_l_geom_place_of_point (k:A ring) (a:A) =
        char_l_geom_place_equiv k
         (ratfunc_place k
           (ring_sub (poly_ring k (:1)) (poly_var k one) (poly_const k a)))`;;

(* The defining properties of the isomorphism for a field k.                 *)
let RATFUNC_EQUIV_CHAR_L_ONE_C = prove
 (`!k:A ring.
        field k
        ==> ring_isomorphism
             (fraction_ring(poly_ring k (:1)),x0_function_field k 1)
             (ratfunc_equiv_char_l_one_c k) /\
            (!c. c IN ring_carrier k
                 ==> ratfunc_equiv_char_l_one_c k
                      ((ring_fractionate (poly_ring k (:1))
                         {y | ring_regular (poly_ring k (:1)) y} o
                        poly_const k) c) = laurent_const k c) /\
            ratfunc_equiv_char_l_one_c k
             (ring_fractionate (poly_ring k (:1))
                {y | ring_regular (poly_ring k (:1)) y}
                (poly_var k one)) = modular_jq k`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ratfunc_equiv_char_l_one_c] THEN
  CONV_TAC SELECT_CONV THEN
  ASM_SIMP_TAC[X0_FUNCTION_FIELD_ONE] THEN
  REWRITE_TAC[SET_RULE `s UNION {a:B} = a INSERT s`] THEN
  MATCH_MP_TAC RATFUNC_SUBFIELD_ISOMORPHISM THEN
  ASM_SIMP_TAC[MODULAR_JQ_TRANSCENDENTAL] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LAURENT_CONST) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LAURENT_FIELD) THEN
  ASM_REWRITE_TAC[field_extension; ring_monomorphism] THEN
  ASM_MESON_TAC[]);;

(* The order of j - c at the place j = a is 1 if c = a and 0 otherwise.      *)
let CHAR_L_GEOM_PLACE_OF_POINT_ORD_JQ_SUB = prove
 (`!(k:A ring) a c.
        field k /\ a IN ring_carrier k /\ c IN ring_carrier k
        ==> curve_ord (x0_function_field k 1) (char_l_geom_place_of_point k a)
             (ring_sub (x0_function_field k 1) (modular_jq k)
                       (laurent_const k c)) =
            if c = a then &1 else &0`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[char_l_geom_place_of_point; char_l_geom_place_equiv] THEN
  MATCH_MP_TAC RATFUNC_ISOMORPHISM_ORD_POINT_SUB THEN
  ASM_SIMP_TAC[RATFUNC_EQUIV_CHAR_L_ONE_C]);;

the_interface := modcurve_charlplace_saved_interface;;
