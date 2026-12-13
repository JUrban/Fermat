(* ========================================================================= *)
(* Descent of the generic modular polynomial: the coefficient bounds.        *)
(* For modular_phigen_descends k h l c cf (the coefficients of the product   *)
(* of X - modular_phiconj k l c i, i = 0..l, are the images of the           *)
(* q-expansions of the rational Laurent series cf n),                        *)
(* MODULAR_PHIGEN_DESCENDS_C_TOP (cf (l + 1) = 1),                           *)
(* MODULAR_PHIGEN_DESCENDS_C_EQ_0 (cf n = 0 for n > l + 1),                  *)
(* MODULAR_PHIGEN_DESCENDS_POLEORDER_LE (every cf n has a pole of order at   *)
(* most l + 1) and MODULAR_PHIGEN_DESCENDS_SUM_JQN_POW_EQ_0 (the sum of the  *)
(* cf n times j(q^l)^n is 0), and MODULAR_POLYNOMIAL_DATA_EVAL_JQN (for      *)
(* modular polynomial data the polynomial over Q(j) vanishes at j(q^N); its  *)
(* proof is the root step of MODULAR_POLYNOMIAL_DATA_MINPOLY_JQN in          *)
(* FLT/modcurve_phi.ml). General lemmas: pole order bounds                   *)
(* laurent_poleorder_le under 0, constants, monotonicity, sums, negation,    *)
(* differences, products, coefficient maps, q-expansion and q-twists         *)
(* (the LAURENT_POLEORDER_LE family), LAURENT_POLEORDER_LE_ORD (by ord),     *)
(* LAURENT_POLEORDER_LE_COEFF_PHIPROD (the coefficients of laurent_phiprod   *)
(* have pole order at most the sum of the bounds of the roots),              *)
(* LAURENT_COEFFMAP_QEXPAND_INJECTIVE and LAURENT_SIMPLEPOLE_MODULAR_JQ.     *)
(* The file needs FLT/modcurve_phigendesc.ml. No new constants.              *)
(* ========================================================================= *)
(* Pruned for this repository: 9 of the 19 theorems of this file are kept.   *)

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
needs "FLT/modcurve_phigenconj.ml";;
needs "FLT/modcurve_phigendesc.ml";;

type_invention_error := true;;

let modcurve_phigencoeff_saved_interface = !the_interface;;

prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Pole order bounds of Laurent series.                                      *)
(* ------------------------------------------------------------------------- *)

let LAURENT_POLEORDER_LE_0 = prove
 (`!(k:A ring) n.
        field k ==> laurent_poleorder_le k (ring_0(laurent_field k)) n`,
  SIMP_TAC[LAURENT_POLEORDER_LE; LRF_COEFF_0]);;

let LAURENT_POLEORDER_LE_CONST = prove
 (`!(k:A ring) c n.
        field k /\ c IN ring_carrier k
        ==> laurent_poleorder_le k (laurent_const k c) n`,
  SIMP_TAC[LAURENT_POLEORDER_LE; LAURENT_CONST] THEN REPEAT STRIP_TAC THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  POP_ASSUM SUBST_ALL_TAC THEN POP_ASSUM MP_TAC THEN INT_ARITH_TAC);;

let LAURENT_POLEORDER_LE_MONO = prove
 (`!(k:A ring) f m n.
        (m:num) <= n /\ laurent_poleorder_le k f m
        ==> laurent_poleorder_le k f n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LAURENT_POLEORDER_LE] THEN STRIP_TAC THEN
  X_GEN_TAC `i:int` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`m:num`; `n:num`] INT_OF_NUM_LE) THEN
  ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC);;

let LAURENT_POLEORDER_LE_ADD = prove
 (`!(k:A ring) f g n.
        field k /\ f IN ring_carrier(laurent_field k) /\
        g IN ring_carrier(laurent_field k) /\
        laurent_poleorder_le k f n /\ laurent_poleorder_le k g n
        ==> laurent_poleorder_le k (ring_add (laurent_field k) f g) n`,
  SIMP_TAC[LAURENT_POLEORDER_LE; LAURENT_COEFF_ADD] THEN
  SIMP_TAC[RING_ADD_LZERO; RING_0]);;

let LAURENT_POLEORDER_LE_NEG = prove
 (`!(k:A ring) f n.
        field k /\ f IN ring_carrier(laurent_field k) /\
        laurent_poleorder_le k f n
        ==> laurent_poleorder_le k (ring_neg (laurent_field k) f) n`,
  SIMP_TAC[LAURENT_POLEORDER_LE; LAURENT_COEFF_NEG] THEN
  SIMP_TAC[RING_NEG_0]);;

let LAURENT_POLEORDER_LE_ORD = prove
 (`!(k:A ring) f n.
        field k /\ f IN ring_carrier(laurent_field k) /\
        ~(f = ring_0(laurent_field k))
        ==> (laurent_poleorder_le k f n <=> --(&n) <= laurent_ord k f)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LAURENT_POLEORDER_LE] THEN
  MP_TAC(ISPECL [`k:A ring`; `f:((1->num)->A)#((1->num)->A)->bool`]
                LAURENT_ORD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [REWRITE_TAC[GSYM INT_NOT_LT] THEN ASM_MESON_TAC[];
    X_GEN_TAC `i:int` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_INT_ARITH_TAC]);;

let LAURENT_POLEORDER_LE_MUL = prove
 (`!(k:A ring) f g (m:num) (n:num).
        field k /\ f IN ring_carrier(laurent_field k) /\
        g IN ring_carrier(laurent_field k) /\
        laurent_poleorder_le k f m /\ laurent_poleorder_le k g n
        ==> laurent_poleorder_le k (ring_mul (laurent_field k) f g) (m + n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_FIELD) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `f = ring_0(laurent_field(k:A ring))` THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; LAURENT_POLEORDER_LE_0] THEN
  ASM_CASES_TAC `g = ring_0(laurent_field(k:A ring))` THEN
  ASM_SIMP_TAC[RING_MUL_RZERO; LAURENT_POLEORDER_LE_0] THEN
  SUBGOAL_THEN
   `~(ring_mul (laurent_field k) f g = ring_0(laurent_field(k:A ring)))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  MAP_EVERY UNDISCH_TAC
   [`laurent_poleorder_le (k:A ring) f m`;
    `laurent_poleorder_le (k:A ring) g n`] THEN
  ASM_SIMP_TAC[LAURENT_POLEORDER_LE_ORD; RING_MUL; LAURENT_ORD_MUL] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN INT_ARITH_TAC);;

let LAURENT_POLEORDER_LE_SUB = prove
 (`!(k:A ring) f g n.
        field k /\ f IN ring_carrier(laurent_field k) /\
        g IN ring_carrier(laurent_field k) /\
        laurent_poleorder_le k f n /\ laurent_poleorder_le k g n
        ==> laurent_poleorder_le k (ring_sub (laurent_field k) f g) n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_sub] THEN
  MATCH_MP_TAC LAURENT_POLEORDER_LE_ADD THEN
  ASM_SIMP_TAC[RING_NEG; LAURENT_POLEORDER_LE_NEG]);;

let LAURENT_POLEORDER_LE_QEXPAND = prove
 (`!(k:A ring) N f n.
        field k /\ ~(N = 0) /\ f IN ring_carrier(laurent_field k)
        ==> (laurent_poleorder_le k (laurent_qexpand k N f) (N * n) <=>
             laurent_poleorder_le k f n)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[LAURENT_POLEORDER_LE; LAURENT_QEXPAND] THEN
  SUBGOAL_THEN `&0:int < &N` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[INT_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  EQ_TAC THEN DISCH_TAC THEN X_GEN_TAC `m:int` THEN DISCH_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `&N * m:int`) THEN
    ASM_SIMP_TAC[MC_INT_DIV_LMUL; INT_DIVIDES_RMUL; INT_DIVIDES_REFL] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[GSYM INT_OF_NUM_MUL; GSYM INT_MUL_RNEG] THEN
    ASM_SIMP_TAC[INT_LT_LMUL_EQ];
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `d:int` SUBST_ALL_TAC o
      REWRITE_RULE[int_divides]) THEN
    ASM_SIMP_TAC[MC_INT_DIV_LMUL] THEN
    UNDISCH_TAC `&N * d < --(&(N * n):int)` THEN
    REWRITE_TAC[GSYM INT_OF_NUM_MUL; GSYM INT_MUL_RNEG] THEN
    ASM_SIMP_TAC[INT_LT_LMUL_EQ]]);;

(* ------------------------------------------------------------------------- *)
(* Modular polynomial data: j(q^N) is a root.                                *)
(* ------------------------------------------------------------------------- *)

the_interface := modcurve_phigencoeff_saved_interface;;
