(* ========================================================================= *)
(* The coefficients of the coset polynomial of j as q-series.                *)
(*                                                                           *)
(* On top of FLT/modcurve_phigen.ml (modular_phigen_descends,                *)
(* laurent_phiprod, modular_phiconj) and, through it,                        *)
(* FLT/modcurve_qparam.ml and FLT/modcurve_jqsum.ml (the q-parameter sums    *)
(* HASSUM_QPARAM_MUL_LAURENT, HASSUM_QPARAM_HECKE_DIAG_MATRIX_SMUL,          *)
(* HASSUM_QPARAM_HECKE_MATRIX_SMUL and HASSUM_JQ_QPARAM).                    *)
(*                                                                           *)
(* Main statement:                                                           *)
(* MODULAR_PHIGEN_DESCENDS_HASSUM_COSETPOLY_COEFF.                           *)
(*                                                                           *)
(* General lemmas: HASSUM_QPARAM_ADD_LAURENT, HASSUM_QPARAM_SUB_LAURENT,     *)
(* HASSUM_QPARAM_CONST_LAURENT (siblings of HASSUM_QPARAM_MUL_LAURENT),      *)
(* HASSUM_QPARAM_QEXPAND (a q-expansion by l summed at the width-l           *)
(* parameter), HASSUM_QPARAM_POLY_COEFF_PRODUCT (coefficients of a product   *)
(* of linear factors) and CEXP_UNIT_GROUP_ZPOW (integer powers of cexp x).   *)
(* ========================================================================= *)
(* Pruned for this repository: 6 of the 7 theorems of this file are kept.    *)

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
needs "FLT/modcurve_phigen.ml";;

let modcurve_phigensum_saved_interface = !the_interface;;

prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Sums at the q-parameter: sums, differences and constants                  *)
(* ------------------------------------------------------------------------- *)

(* A Laurent series A over C sums to f at the width-h parameter when for     *)
(* every z in the upper half plane the sum over all integers m of            *)
(* laurent_coeff m A * nome h (m z) is f z (family_sums over (:int)). These  *)
(* properties pass to sums and differences and hold for the constants 1 and  *)
(* 0 (sub, one, zero).                                                       *)
let HASSUM_QPARAM_ADD_LAURENT = prove
 (`!(h:real) A B (f:complex->complex) g.
        A IN ring_carrier(laurent_field complex_ring) /\
        B IN ring_carrier(laurent_field complex_ring) /\
        (!z. z IN upper_halfplane
             ==> ((\m:int. laurent_coeff complex_ring m A *
                           nome h (Cx(real_of_int m) * z)) family_sums (f z))
                  (:int)) /\
        (!z. z IN upper_halfplane
             ==> ((\m:int. laurent_coeff complex_ring m B *
                           nome h (Cx(real_of_int m) * z)) family_sums (g z))
                  (:int))
        ==> !z. z IN upper_halfplane
                ==> ((\m:int. laurent_coeff complex_ring m
                                (ring_add (laurent_field complex_ring) A B) *
                              nome h (Cx(real_of_int m) * z))
                     family_sums (f z + g z)) (:int)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[LAURENT_COEFF_ADD; FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES] THEN
  REWRITE_TAC[COMPLEX_ADD_RDISTRIB] THEN
  MATCH_MP_TAC FAMILY_SUMS_ADD THEN ASM_SIMP_TAC[]);;


let HASSUM_QPARAM_SUB_LAURENT = prove
 (`!(h:real) A B (f:complex->complex) g.
        A IN ring_carrier(laurent_field complex_ring) /\
        B IN ring_carrier(laurent_field complex_ring) /\
        (!z. z IN upper_halfplane
             ==> ((\m:int. laurent_coeff complex_ring m A *
                           nome h (Cx(real_of_int m) * z)) family_sums (f z))
                  (:int)) /\
        (!z. z IN upper_halfplane
             ==> ((\m:int. laurent_coeff complex_ring m B *
                           nome h (Cx(real_of_int m) * z)) family_sums (g z))
                  (:int))
        ==> !z. z IN upper_halfplane
                ==> ((\m:int. laurent_coeff complex_ring m
                                (ring_sub (laurent_field complex_ring) A B) *
                              nome h (Cx(real_of_int m) * z))
                     family_sums (f z - g z)) (:int)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_sub] THEN
  ASM_SIMP_TAC[LAURENT_COEFF_ADD; LAURENT_COEFF_NEG; RING_NEG;
               FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES] THEN
  REWRITE_TAC[GSYM complex_sub; COMPLEX_SUB_RDISTRIB] THEN
  MATCH_MP_TAC FAMILY_SUMS_SUB THEN ASM_SIMP_TAC[]);;


let HASSUM_QPARAM_CONST_LAURENT = prove
 (`!(h:real) z.
        ((\m:int. laurent_coeff complex_ring m
                    (ring_1 (laurent_field complex_ring)) *
                  nome h (Cx(real_of_int m) * z)) family_sums (Cx(&1)))
         (:int) /\
        ((\m:int. laurent_coeff complex_ring m
                    (ring_0 (laurent_field complex_ring)) *
                  nome h (Cx(real_of_int m) * z)) family_sums (Cx(&0)))
                      (:int)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `ring_1 (laurent_field complex_ring) =
    ring_pow (laurent_field complex_ring) (laurent_t complex_ring) 0`
  SUBST1_TAC THENL [REWRITE_TAC[ring_pow]; ALL_TAC] THEN
  SIMP_TAC[LAURENT_COEFF_T_POW; LRF_COEFF_0; FIELD_COMPLEX_RING;
           COMPLEX_RING_CLAUSES; COMPLEX_MUL_LZERO] THEN
  CONJ_TAC THENL
   [W(MP_TAC o PART_MATCH (lhand o rand)
       (ISPECL [`(:int)`; `{&0:int}`] FAMILY_SUMS_SUPERSET) o snd) THEN
    REWRITE_TAC[SUBSET_UNIV; IN_UNIV; IN_SING] THEN
    ANTS_TAC THENL
     [SIMP_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`{&0:int}`;
      `\m:int. (if m = &0 then Cx(&1) else Cx(&0)) *
               nome h (Cx(real_of_int m) * z)`] FAMILY_SUMS_FINITE) THEN
    REWRITE_TAC[FINITE_SING; VSUM_SING; int_of_num_th] THEN
    REWRITE_TAC[nome; COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO; complex_div;
                CEXP_0; COMPLEX_MUL_LID];
    MP_TAC(ISPECL [`{}:int->bool`; `\m:int. Cx(&0)`] FAMILY_SUMS_FINITE) THEN
    REWRITE_TAC[FINITE_EMPTY; VSUM_CLAUSES; GSYM COMPLEX_VEC_0] THEN
    MATCH_MP_TAC(TAUT `(q <=> p) ==> p ==> q`) THEN
    MATCH_MP_TAC FAMILY_SUMS_SUPERSET THEN
    REWRITE_TAC[EMPTY_SUBSET; NOT_IN_EMPTY; COMPLEX_VEC_0]]);;


(* ------------------------------------------------------------------------- *)
(* A q-expansion summed at the wider parameter                               *)
(* ------------------------------------------------------------------------- *)

(* If laurent_qexpand l x sums to f at width l then x sums to f at width 1,  *)
(* by reindexing the sum over the multiples of l.                            *)
let HASSUM_QPARAM_QEXPAND = prove
 (`!(l:num) x (f:complex->complex).
        ~(l = 0) /\ x IN ring_carrier(laurent_field complex_ring) /\
        (!z. z IN upper_halfplane
             ==> ((\m:int. laurent_coeff complex_ring m
                             (laurent_qexpand complex_ring l x) *
                           nome (&l) (Cx(real_of_int m) * z))
                  family_sums (f z)) (:int))
        ==> !z. z IN upper_halfplane
                ==> ((\m:int. laurent_coeff complex_ring m x *
                              nome (&1) (Cx(real_of_int m) * z))
                     family_sums (f z)) (:int)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[LAURENT_QEXPAND; FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES] THEN
  W(MP_TAC o PART_MATCH (lhand o rand)
     (ISPECL [`(:int)`; `IMAGE (\n:int. &l * n) (:int)`] FAMILY_SUMS_SUPERSET)
     o
     lhand o snd) THEN
  REWRITE_TAC[SUBSET_UNIV; IN_UNIV; IN_IMAGE] THEN ANTS_TAC THENL
   [X_GEN_TAC `m:int` THEN DISCH_TAC THEN
    SUBGOAL_THEN `~((&l:int) divides m)` (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[int_divides] THEN ASM_MESON_TAC[INT_MUL_SYM]; ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0];
    DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) FAMILY_SUMS_REINDEX o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_UNIV] THEN REPEAT GEN_TAC THEN
    MATCH_MP_TAC(INT_RING `~(a:int = &0) ==> a * x = a * y ==> x = y`) THEN
    ASM_REWRITE_TAC[INT_OF_NUM_EQ];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC(ONCE_REWRITE_RULE[IMP_CONJ] FAMILY_SUMS_EQ) THEN
  REWRITE_TAC[IN_UNIV; o_THM] THEN X_GEN_TAC `n:int` THEN
  SUBGOAL_THEN `(&l:int) divides &l * n /\ (&l * n) div &l = n`
   (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC INT_DIVIDES_RMUL THEN REWRITE_TAC[INT_DIVIDES_REFL];
      ASM_SIMP_TAC[INT_DIV_MUL; INT_OF_NUM_EQ]];
    ALL_TAC] THEN
  AP_TERM_TAC THEN REWRITE_TAC[nome] THEN AP_TERM_TAC THEN
  REWRITE_TAC[int_mul_th; int_of_num_th; CX_MUL] THEN
  SUBGOAL_THEN `~(Cx(&l) = Cx(&0))` MP_TAC THENL
   [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; ALL_TAC] THEN
  CONV_TAC COMPLEX_FIELD);;


(* ------------------------------------------------------------------------- *)
(* Coefficients of a product of linear factors                               *)
(* ------------------------------------------------------------------------- *)

(* If A i sums to f i at width h for every i in a finite set s, then the     *)
(* n-th coefficient of the product over s of X - A i sums to the n-th        *)
(* coefficient of the product over s of X - f i z, by induction on s with    *)
(* COEFF_POLY_MUL_X_MINUS.                                                   *)
let HASSUM_QPARAM_POLY_COEFF_PRODUCT = prove
 (`!(h:real) (s:K->bool) A (f:K->complex->complex).
        &0 < h /\ FINITE s /\
        (!i. i IN s ==> A i IN ring_carrier(laurent_field complex_ring)) /\
        (!i z. i IN s /\ z IN upper_halfplane
               ==> ((\m:int. laurent_coeff complex_ring m (A i) *
                             nome h (Cx(real_of_int m) * z))
                    family_sums (f i z)) (:int))
        ==> !n z.
              z IN upper_halfplane
              ==> ((\m:int. laurent_coeff complex_ring m
                              (coeff n
                                (ring_product
                                  (poly_ring (laurent_field complex_ring) (:1))
                                  s
                                  (\i. poly_sub (laurent_field complex_ring)
                                        (poly_var (laurent_field complex_ring)
                                                  one)
                                        (poly_const
                                          (laurent_field complex_ring)
                                          (A i))))) *
                            nome h (Cx(real_of_int m) * z))
                   family_sums (coeff n
                       (ring_product (poly_ring complex_ring (:1)) s
                         (\i. poly_sub complex_ring (poly_var complex_ring one)
                                (poly_const complex_ring (f i z)))))) (:int)`,
  let lemx = prove
   (`!(r:B ring) a.
        a IN ring_carrier r
        ==> poly_sub r (poly_var r one) (poly_const r a) IN
            ring_carrier(poly_ring r (:1))`,
    REWRITE_TAC[POLY_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV] THEN
    SIMP_TAC[RING_POLYNOMIAL_SUB; RING_POLYNOMIAL_VAR;
             RING_POLYNOMIAL_CONST])
  and lemp = prove
   (`!(r:B ring) (s:K->bool) g.
        ring_polynomial r (ring_product (poly_ring r (:1)) s g)`,
    REPEAT GEN_TAC THEN
    MP_TAC(ISPECL [`poly_ring (r:B ring) (:1)`; `s:K->bool`;
                   `g:K->(1->num)->B`] RING_PRODUCT) THEN
    SIMP_TAC[POLY_RING_CLAUSES; IN_ELIM_THM])
  and lemc = prove
   (`!x y. ring_sub complex_ring x y = x - y`,
    REWRITE_TAC[ring_sub; COMPLEX_RING_CLAUSES; complex_sub]) in
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[IMP_CONJ] THEN SPEC_TAC(`s:K->bool`,`s:K->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[RING_PRODUCT_CLAUSES; POLY_RING_CLAUSES; COEFF_POLY_1] THEN
    REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES; HASSUM_QPARAM_CONST_LAURENT];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:K`; `s:K->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[IN_INSERT] THEN
  DISCH_THEN(fun ih -> DISCH_TAC THEN DISCH_TAC THEN MP_TAC ih) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN DISCH_TAC THEN
  SUBGOAL_THEN `A(x:K) IN ring_carrier(laurent_field complex_ring)`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_PRODUCT_CLAUSES; lemx; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  REWRITE_TAC[POLY_RING_CLAUSES] THEN
  ASM_SIMP_TAC[COEFF_POLY_MUL_X_MINUS; lemp; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  REWRITE_TAC[lemc] THEN
  X_GEN_TAC `n:num` THEN MATCH_MP_TAC HASSUM_QPARAM_SUB_LAURENT THEN
  REPEAT CONJ_TAC THENL
   [COND_CASES_TAC THEN ASM_SIMP_TAC[RING_0] THEN
    SMT_TAC[lemp; RING_POLYNOMIAL_COEFF];
    MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[] THEN
    SMT_TAC[lemp; RING_POLYNOMIAL_COEFF];
    COND_CASES_TAC THEN ASM_SIMP_TAC[HASSUM_QPARAM_CONST_LAURENT];
    MATCH_MP_TAC HASSUM_QPARAM_MUL_LAURENT THEN ASM_SIMP_TAC[] THEN
    SMT_TAC[lemp; RING_POLYNOMIAL_COEFF]]);;


(* ------------------------------------------------------------------------- *)
(* The coset polynomial of j as q-series                                     *)
(* ------------------------------------------------------------------------- *)

(* Integer powers of a complex exponential in the unit group of C.           *)
let CEXP_UNIT_GROUP_ZPOW = prove
 (`!x m. group_zpow (unit_group complex_ring) (cexp x) m =
         cexp(Cx(real_of_int m) * x)`,
  GEN_TAC THEN
  MATCH_MP_TAC(MESON[INT_IMAGE]
   `(!n. P(&n)) /\ (!n. P(-- &n)) ==> !m:int. P m`) THEN
  REWRITE_TAC[GROUP_ZPOW_POW; UNIT_GROUP_POW; UNIT_GROUP; COMPLEX_RING_POW;
              COMPLEX_RING_INV] THEN
  REWRITE_TAC[int_of_num_th; int_neg_th; CX_NEG; COMPLEX_MUL_LNEG; CEXP_NEG;
              CEXP_N]);;


the_interface := modcurve_phigensum_saved_interface;;
