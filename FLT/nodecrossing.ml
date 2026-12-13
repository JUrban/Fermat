(* ========================================================================= *)
(* Crossing presentations at the node of the localized modular ring: for the *)
(* ring R = node_localized_at_point (l,k) (coeff_subring v K) red (1 * q) a  *)
(* (a^q) of quotients of q-expansion polynomials whose denominators do not   *)
(* vanish at (a, a^q): R is local with units the f whose numerator does not  *)
(* vanish there; at a place W of modular_function_field_bar l hq (1 * q)     *)
(* centred at (a, a^q) every f in R has a value in v, giving a ring          *)
(* homomorphism ev; and for a crossing presentation G' H' = pi^(3 eK) w with *)
(* maximal ideal (pi, G', H') at the node a = 0, two centred places where G' *)
(* has the same value c (c m = q^3) give every g in R values c1, c2 with     *)
(* q^n | c1 - c2 for all n; the same at the node a = 1728 with 2 in place    *)
(* of 3. As in FLT/nodelocalized.ml: the valuation subring is v of l with    *)
(* maximal ideal m and red: v -> k with kernel m; the coefficient subring is *)
(* coeff_subring v K; the residue map is red; f has the value c at W when f  *)
(* IN W /\ (f = laurent_const l c \/ &0 < curve_ord F W (f - c)); that W is  *)
(* centred at (a, a^q) is written out by two existentials.                   *)
(* ========================================================================= *)
(* Pruned for this repository: 2 of the 28 theorems of this file are kept.   *)
type_invention_error := false;;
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
needs "Algebra/hopf.ml";;
needs "Algebra/powseries.ml";;
needs "Library/binomial.ml";;
type_invention_error := false;;
needs "Library/pocklington.ml";;
type_invention_error := false;;
needs "Library/wo.ml";;
type_invention_error := false;;
needs "Library/card.ml";;
type_invention_error := false;;
needs "Library/prime.ml";;
type_invention_error := false;;
needs "Library/iter.ml";;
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
needs "FLT/nodecoeffdvr.ml";;
type_invention_error := false;;
needs "FLT/nodelocalized.ml";;
type_invention_error := false;;
needs "FLT/modcurve_charpred.ml";;
type_invention_error := false;;
needs "FLT/curvetaylor.ml";;
type_invention_error := false;;
needs "FLT/curveintmodel.ml";;
type_invention_error := false;;
needs "FLT/jzerohecke.ml";;
type_invention_error := false;;
needs "FLT/finflat.ml";;
needs "FLT/powsubst.ml";;
type_invention_error := false;;
needs "FLT/modcurve_fibremodel.ml";;
type_invention_error := true;;

let nodecrossing_saved_interface = !the_interface;;

prioritize_num();;

(* If g takes the nonzero value c at the place w, then the inverse of g    *)
(* lies in w and takes the value c^-1 at w (general).                       *)
let CURVE_HAS_VALUE_INV = prove
 (`!k l (h:A->B) w g c.
        field k /\ ring_homomorphism(k,l) h /\ curve_place (k,l) h w /\
        g IN w /\ c IN ring_carrier k /\ ~(c = ring_0 k) /\
        (g = h c \/ &0 < curve_ord l w (ring_sub l g (h c)))
        ==> ring_inv l g IN w /\
            (ring_inv l g = h(ring_inv k c) \/
             &0 < curve_ord l w (ring_sub l (ring_inv l g) (h(ring_inv k c))))`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP CURVE_PLACE_MAXIMAL_IDEAL_CANONICAL) THEN
  ABBREV_TAC `m = {y:B | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))}` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `ring_ideal (subring_generated l w) (m:B->bool)` MP_TAC THENL
   [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MP_TAC(MATCH_MP (REWRITE_RULE[IMP_CONJ] IN_RING_IDEAL_NEG) th) THEN
    MP_TAC(MATCH_MP (REWRITE_RULE[IMP_CONJ] IN_RING_IDEAL_ADD) th) THEN
    MP_TAC(MATCH_MP (REWRITE_RULE[IMP_CONJ] IN_RING_IDEAL_LMUL) th)) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
  REWRITE_TAC[SUBRING_GENERATED] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `!g c. g IN w /\ c IN ring_carrier k
          ==> ((g = (h:A->B) c \/ &0 < curve_ord l w (ring_sub l g (h c))) <=>
               ring_sub l g (h c) IN m)`
  (fun th -> FIRST_X_ASSUM(MP_TAC o check (is_disj o concl)) THEN
             ASM_SIMP_TAC[th; RING_INV] THEN DISCH_TAC THEN
             ASSUME_TAC th) THENL
   [MAP_EVERY X_GEN_TAC [`g1:B`; `c1:A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(g1:B) IN ring_carrier l /\ (h:A->B) c1 IN ring_carrier l`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_sub l (g1:B) ((h:A->B) c1) IN w` ASSUME_TAC THENL
     [MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                   `m:B->bool`; `ring_sub l (g1:B) ((h:A->B) c1)`]
      CURVE_PLACE_IDEAL_ORD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RING_SUB_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_1 l IN (m:B->bool))` ASSUME_TAC THENL
   [EXPAND_TAC "m" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL; RING_INV_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(h:A->B) c IN w /\ h(ring_inv k c) IN w /\
    ring_mul l (h(ring_inv k c)) (h c) = ring_1 l`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; GSYM(MATCH_MP RING_HOMOMORPHISM_MUL
      (ASSUME `ring_homomorphism(k,l) (h:A->B)`))] THEN
    ASM_SIMP_TAC[FIELD_MUL_LINV; MATCH_MP RING_HOMOMORPHISM_1
      (ASSUME `ring_homomorphism(k,l) (h:A->B)`)];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((g:B) IN m)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(ring_1 l IN (m:B->bool))` THEN
    REWRITE_TAC[] THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[IMP_IMP]) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(h:A->B) c = ring_add l g (ring_neg l (ring_sub l g (h c)))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `!R g x:B. x = ring_add R g (ring_neg R (ring_sub R g x))`) THEN
      ASM SET_TAC[];
      FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[IMP_IMP]) THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((g:B) = ring_0 l) /\ ring_inv l g IN w` STRIP_ASSUME_TAC
  THENL
   [UNDISCH_TAC `~((g:B) IN m)` THEN EXPAND_TAC "m" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[DE_MORGAN_THM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_INV] THEN
  SUBGOAL_THEN
   `ring_sub l (ring_inv l g) ((h:A->B)(ring_inv k c)) =
    ring_mul l (ring_mul l (ring_inv l g) (h(ring_inv k c)))
               (ring_neg l (ring_sub l g (h c)))`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `(g:B) IN ring_carrier l /\ (h:A->B) c IN ring_carrier l /\
                  h(ring_inv k c) IN ring_carrier l`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (RING_RULE
     `!R g gi cc ci:B.
        ring_mul R gi g = ring_1 R /\ ring_mul R ci cc = ring_1 R
        ==> ring_sub R gi ci =
            ring_mul R (ring_mul R gi ci) (ring_neg R (ring_sub R g cc))`))
    THEN ASM_SIMP_TAC[RING_INV; FIELD_MUL_LINV];
    ALL_TAC] THEN
  FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[IMP_IMP]) THEN CONJ_TAC THENL
   [ASM_SMT_TAC[IN_SUBRING_MUL];
    FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[IMP_IMP]) THEN
    ASM_REWRITE_TAC[]]);;

(* A function takes at most one value at a place (general).               *)
let CURVE_HAS_VALUE_UNIQUE = prove
 (`!k l (h:A->B) w g c d.
        field k /\ ring_homomorphism(k,l) h /\ curve_place (k,l) h w /\
        g IN w /\ c IN ring_carrier k /\ d IN ring_carrier k /\
        (g = h c \/ &0 < curve_ord l w (ring_sub l g (h c))) /\
        (g = h d \/ &0 < curve_ord l w (ring_sub l g (h d)))
        ==> c = d`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP CURVE_PLACE_MAXIMAL_IDEAL_CANONICAL) THEN
  ABBREV_TAC `m = {y:B | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))}` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `ring_ideal (subring_generated l w) (m:B->bool)` MP_TAC THENL
   [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MP_TAC(MATCH_MP (REWRITE_RULE[IMP_CONJ] IN_RING_IDEAL_NEG) th) THEN
    MP_TAC(MATCH_MP (REWRITE_RULE[IMP_CONJ] IN_RING_IDEAL_ADD) th) THEN
    MP_TAC(MATCH_MP (REWRITE_RULE[IMP_CONJ] IN_RING_IDEAL_LMUL) th)) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
  REWRITE_TAC[SUBRING_GENERATED] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `!g c. g IN w /\ c IN ring_carrier k
          ==> ((g = (h:A->B) c \/ &0 < curve_ord l w (ring_sub l g (h c))) <=>
               ring_sub l g (h c) IN m)`
  (fun th -> REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_disj o concl))) THEN
             ASM_SIMP_TAC[th] THEN REPEAT DISCH_TAC THEN
             ASSUME_TAC th) THENL
   [MAP_EVERY X_GEN_TAC [`g1:B`; `c1:A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(g1:B) IN ring_carrier l /\ (h:A->B) c1 IN ring_carrier l`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_sub l (g1:B) ((h:A->B) c1) IN w` ASSUME_TAC THENL
     [MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                   `m:B->bool`; `ring_sub l (g1:B) ((h:A->B) c1)`]
      CURVE_PLACE_IDEAL_ORD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RING_SUB_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_1 l IN (m:B->bool))` ASSUME_TAC THENL
   [EXPAND_TAC "m" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL; RING_INV_1];
    ALL_TAC] THEN
  ASM_CASES_TAC `c:A = d` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(ring_sub k (d:A) c = ring_0 k)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(h:A->B) (ring_sub k d c) IN w /\ h(ring_inv k (ring_sub k d c)) IN w /\
    ring_mul l (h(ring_inv k (ring_sub k d c))) (h (ring_sub k d c)) =
    ring_1 l`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; RING_SUB; GSYM(MATCH_MP RING_HOMOMORPHISM_MUL
      (ASSUME `ring_homomorphism(k,l) (h:A->B)`))] THEN
    ASM_SIMP_TAC[FIELD_MUL_LINV; RING_SUB; MATCH_MP RING_HOMOMORPHISM_1
      (ASSUME `ring_homomorphism(k,l) (h:A->B)`)];
    ALL_TAC] THEN
  UNDISCH_TAC `~(ring_1 l IN (m:B->bool))` THEN REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && rand(concl th) = `ring_1 (l:B ring)`)) THEN
  FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[IMP_IMP]) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(g:B) IN ring_carrier l /\ (h:A->B) c IN ring_carrier l /\
                h d IN ring_carrier l`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB
    (ASSUME `ring_homomorphism(k,l) (h:A->B)`)] THEN
  SUBGOAL_THEN
   `ring_sub l ((h:A->B) d) (h c) =
    ring_add l (ring_sub l g (h c)) (ring_neg l (ring_sub l g (h d)))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(RING_RULE
     `!R g x y:B. ring_sub R y x =
                  ring_add R (ring_sub R g x) (ring_neg R (ring_sub R g y))`)
    THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[IMP_IMP]) THEN
    ASM_SIMP_TAC[]]);;

the_interface := nodecrossing_saved_interface;;
