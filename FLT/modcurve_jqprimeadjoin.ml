(* ========================================================================== *)
(* The q-expansion j(q^d) and the adjoined q-expansions at two primes: for d *)
(* nonzero and distinct primes l, l', j(q^d) lies in the subfield of Q((q))  *)
(* generated over the constants by j(q^(d l)), j(q^(d l')) and j(q^(d l      *)
(* l')); with five general lemmas (roots of unity in an extension field,     *)
(* order of a q-twist, slices of integer bivariate polynomials, products of  *)
(* linear factors). No new constants.                                        *)
(* ========================================================================== *)
(* Pruned for this repository: 5 of the 6 theorems of this file are kept.    *)

let modcurve_jqprimeadjoin_saved_interface = !the_interface;;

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
needs "FLT/polyrange.ml";;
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
needs "100/perfect.ml";;
needs "100/sqrt.ml";;
needs "Multivariate/lpspaces.ml";;
needs "100/fourier.ml";;
needs "FLT/modcurve_laurent.ml";;
needs "FLT/modcurve_jq.ml";;
needs "FLT/modcurve_phi.ml";;
needs "FLT/mf_dedpsi.ml";;
needs "FLT/valuationext.ml";;
needs "FLT/modcurve_phigen.ml";;
needs "FLT/modcurve_phigendesc.ml";;
needs "FLT/modcurve_jqnsep.ml";;
needs "FLT/modcurve_phigenslot.ml";;

prioritize_real();;

(* -------------------------------------------------------------------------- *)
(* FIELD_EXTENSION_ROOT_OF_UNITY_EXISTS: general: a field k whose             *)
(* characteristic does not divide n > 0 has a field extension h:k->L (L a     *)
(* field) containing an element z of multiplicative order n.                  *)
(* -------------------------------------------------------------------------- *)
let FIELD_EXTENSION_ROOT_OF_UNITY_EXISTS = prove
 (`!(k:A ring) n.
        field k /\ ~(n = 0) /\ ~(ring_char k divides n)
        ==> ?(l:(A#num)ring) (h:A->A#num) z.
              field_extension(k,l) h /\ z IN ring_carrier l /\
              ring_order l z = n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` ALGEBRAIC_CLOSURE_EXISTS_BIGENOUGH) THEN
  ASM_REWRITE_TAC[algebraic_extension] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:(A#num)ring`
   (X_CHOOSE_THEN `h:A->A#num` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`l:(A#num)ring`; `h:A->A#num`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_char(l:(A#num)ring) = ring_char(k:A ring)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_CHAR_MONOMORPHIC_IMAGE; field_extension]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:(A#num)ring`; `n:num`]
    PRIMITIVE_ROOT_OF_UNITY_EXISTS) THEN
  ANTS_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[FIELD_IMP_INTEGRAL_DOMAIN; field_extension];
    MATCH_MP_TAC ALGEBRAICALLY_CLOSED_FIELD_POLY_SPLITS THEN
    ASM_REWRITE_TAC[INST_TYPE [`:1`,`:V`] POLY_CLAUSES] THEN
    MATCH_MP_TAC RING_SUB THEN REWRITE_TAC[RING_1] THEN
    MATCH_MP_TAC RING_POW THEN REWRITE_TAC[POLY_VAR; IN_UNIV]]);;

(* -------------------------------------------------------------------------- *)
(* LAURENT_ORD_QTWIST: general: the q-twist by a nonzero constant preserves   *)
(* the order of a nonzero Laurent series.                                     *)
(* -------------------------------------------------------------------------- *)
let LAURENT_ORD_QTWIST = prove
 (`!(k:A ring) u (z:((1->num)->A)#((1->num)->A)->bool).
        field k /\ u IN ring_carrier k /\ ~(u = ring_0 k) /\
        z IN ring_carrier(laurent_field k)
        ==> laurent_ord k (laurent_qtwist k u z) = laurent_ord k z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `u IN group_carrier(unit_group(k:A ring))` ASSUME_TAC THENL
   [REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN ASM_MESON_TAC[FIELD_UNIT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. laurent_coeff k i (laurent_qtwist k u z) = ring_0 k <=>
        laurent_coeff k i z = ring_0 (k:A ring)`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:int` THEN ASM_SIMP_TAC[LAURENT_COEFF_QTWIST] THEN
    MP_TAC(ISPECL [`unit_group(k:A ring)`; `u:A`; `i:int`] GROUP_ZPOW) THEN
    ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[FIELD_UNIT] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[FIELD_MUL_EQ_0; LAURENT_COEFF_IN_CARRIER];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[laurent_ord]);;

(* -------------------------------------------------------------------------- *)
(* LAURENT_ZPOLY2_SLICE_POLY_EXTEND: general: mapping the coefficients of the *)
(* X-slice polynomial of an integer bivariate polynomial along a coefficient  *)
(* map h gives the slice over the image (an inline step of                    *)
(* MODULAR_PHIGEN_SPLITS_PRIME_AT_SLOT, promoted).                            *)
(* -------------------------------------------------------------------------- *)
let LAURENT_ZPOLY2_SLICE_POLY_EXTEND = prove
 (`!(k:A ring) (c:num->num->int) m x.
        field k /\ x IN ring_carrier(laurent_field k) /\
        (!a b. m < b ==> c a b = &0)
        ==> (\a. poly_extend (integer_ring,laurent_field k)
                   (ring_of_int (laurent_field k)) (\v:1. x) a) o
            (\a:1->num b:1->num. c (a one) (b one)) =
            (\v:1->num. ring_sum (laurent_field k) (0..m)
               (\b. ring_mul (laurent_field k)
                     (laurent_const k (ring_of_int k (c (v one) b)))
                     (ring_pow (laurent_field k) x b)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `v:1->num` THEN
  REWRITE_TAC[o_THM] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  MP_TAC(ISPECL [`integer_ring`; `\j. (c:num->num->int) ((v:1->num) one) j`;
                 `m:num`] POLY_RING_OF_COEFFS) THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[INTEGER_RING; IN_UNIV] THEN ANTS_TAC THENL
   [ASM_MESON_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`integer_ring`; `laurent_field (k:A ring)`;
                 `ring_of_int (laurent_field (k:A ring))`;
                 `\v:1. (x:((1->num)->A)#((1->num)->A)->bool)`;
                 `\b:1->num. (c:num->num->int) ((v:1->num) one) (b one)`;
                 `m:num`] POLY_EXTEND_UNIVARIATE_LE) THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; LAURENT_FIELD] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(MATCH_MP RING_HOMOMORPHISM_RING_OF_INT (ASSUME
   `ring_homomorphism(k,laurent_field k) (laurent_const (k:A ring))`)) THEN
  SIMP_TAC[]);;

(* -------------------------------------------------------------------------- *)
(* POLY_X_MINUS_PRODUCT_SPLITS_ROOTS: general: a finite product of linear     *)
(* factors X - a i over an integral domain splits and its roots are exactly   *)
(* the a i.                                                                   *)
(* -------------------------------------------------------------------------- *)
let POLY_X_MINUS_PRODUCT_SPLITS_ROOTS =
  let RPOLY = prove
   (`!(r:A ring) p.
        p IN ring_carrier(poly_ring r (:1)) ==> ring_polynomial r p`,
    SIMP_TAC[POLY_RING_CLAUSES; IN_ELIM_THM]) in
  prove
 (`!(r:A ring) a (f:K->A) s.
        integral_domain r /\ FINITE s /\ a IN ring_carrier r /\
        (!i. i IN s ==> f i IN ring_carrier r)
        ==> poly_splits r
             (ring_mul (poly_ring r (:1))
               (poly_sub r (poly_var r one) (poly_const r a))
               (ring_product (poly_ring r (:1)) s
                 (\i. poly_sub r (poly_var r one) (poly_const r (f i))))) /\
            !y. y IN ring_carrier r
                ==> (poly_eval r
                      (ring_mul (poly_ring r (:1))
                        (poly_sub r (poly_var r one) (poly_const r a))
                        (ring_product (poly_ring r (:1)) s
                          (\i. poly_sub r (poly_var r one)
                                 (poly_const r (f i))))) y = ring_0 r <=>
                     y = a \/ ?i. i IN s /\ y = f i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!b:A. b IN ring_carrier r
          ==> poly_sub r (poly_var r one) (poly_const r b) IN
              ring_carrier(poly_ring r (:1))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    REWRITE_TAC[INST_TYPE [`:1`,`:V`] POLY_CLAUSES] THEN
    MATCH_MP_TAC RING_SUB THEN ASM_REWRITE_TAC[POLY_VAR; POLY_CONST; IN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_product (poly_ring r (:1)) s
      (\i. poly_sub r (poly_var r one) (poly_const r ((f:K->A) i))) IN
    ring_carrier(poly_ring r (:1))`
  ASSUME_TAC THENL [REWRITE_TAC[RING_PRODUCT]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[POLY_RING_CLAUSES] THEN MATCH_MP_TAC POLY_SPLITS_MUL THEN
    ASM_SIMP_TAC[POLY_SPLITS_X_MINUS_A] THEN
    MATCH_MP_TAC POLY_SPLITS_PRODUCT THEN ASM_SIMP_TAC[POLY_SPLITS_X_MINUS_A];
    ALL_TAC] THEN
  X_GEN_TAC `y:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!b:A. b IN ring_carrier r
          ==> poly_eval r (poly_sub r (poly_var r one) (poly_const r b)) y =
              ring_sub r y b`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[POLY_EVAL_SUB; RPOLY; POLY_VAR; POLY_CONST; IN_UNIV;
                 POLY_EVAL_VAR; POLY_EVAL_CONST];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`;
                 `poly_sub (r:A ring) (poly_var r one) (poly_const r (a:A))`;
                 `ring_product (poly_ring r (:1)) s
                   (\i. poly_sub r (poly_var r one)
                          (poly_const r ((f:K->A) i)))`; `y:A`]
    POLY_EVAL_MUL) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RPOLY]; ALL_TAC] THEN
  REWRITE_TAC[POLY_RING_CLAUSES] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[POLY_EVAL_RING_PRODUCT] THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_SUB; RING_PRODUCT;
               INTEGRAL_DOMAIN_PRODUCT_EQ_0; RING_SUB_EQ_0] THEN
  MATCH_MP_TAC(TAUT `(q <=> r) ==> (p \/ q <=> p \/ r)`) THEN
  AP_TERM_TAC THEN ABS_TAC THEN ASM_SMT_TAC[RING_SUB_EQ_0]);;

(* -------------------------------------------------------------------------- *)
(* LAURENT_ZPOLY2_SLICE_IN_SUBFIELD: general: the X-slice polynomial at x of  *)
(* an integer bivariate polynomial of degree at most m lies over any subfield *)
(* of the Laurent series field that contains the constants and x.             *)
(* -------------------------------------------------------------------------- *)
let LAURENT_ZPOLY2_SLICE_IN_SUBFIELD = prove
 (`!(k:A ring) s (c:num->num->int) m x.
        field k /\
        IMAGE (laurent_const k) (ring_carrier k) SUBSET
          ring_carrier(subfield_generated (laurent_field k) s) /\
        x IN ring_carrier(subfield_generated (laurent_field k) s) /\
        (!a b. m < a ==> c a b = &0)
        ==> (\v:1->num. ring_sum (laurent_field k) (0..m)
              (\b. ring_mul (laurent_field k)
                    (laurent_const k (ring_of_int k (c (v one) b)))
                    (ring_pow (laurent_field k) x b))) IN
            ring_carrier(poly_ring (subfield_generated (laurent_field k) s)
                                   (:1))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `x IN ring_carrier(laurent_field(k:A ring))` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j b. ring_mul (laurent_field k)
           (laurent_const k (ring_of_int k ((c:num->num->int) j b)))
           (ring_pow (laurent_field k) x b) IN
          ring_carrier(subfield_generated (laurent_field(k:A ring)) s)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    ONCE_REWRITE_TAC[GSYM(ISPECL
      [`laurent_field(k:A ring)`;
       `s:(((1->num)->A)#((1->num)->A)->bool)->bool`]
      RING_POW_SUBFIELD_GENERATED)] THEN
    ONCE_REWRITE_TAC[GSYM(ISPECL
      [`laurent_field(k:A ring)`;
       `s:(((1->num)->A)#((1->num)->A)->bool)->bool`]
      (el 5 (CONJUNCTS SUBFIELD_GENERATED)))] THEN
    MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[RING_POW] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o
      check (is_binary "SUBSET" o concl)) THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN REWRITE_TAC[RING_OF_INT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subfield_generated (laurent_field(k:A ring)) s`;
                 `\j. ring_sum (laurent_field(k:A ring)) (0..m)
                      (\b. ring_mul (laurent_field k)
                        (laurent_const k (ring_of_int k
                          ((c:num->num->int) j b)))
                        (ring_pow (laurent_field k) x b))`;
                 `m:num`] POLY_RING_OF_COEFFS) THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN ANTS_TAC THENL
   [CONJ_TAC THEN X_GEN_TAC `j:num` THENL
     [MP_TAC(ISPECL [`laurent_field(k:A ring)`;
                     `s:(((1->num)->A)#((1->num)->A)->bool)->bool`;
                     `0..m`;
                     `\b. ring_mul (laurent_field(k:A ring))
                        (laurent_const k (ring_of_int k
                          ((c:num->num->int) j b)))
                        (ring_pow (laurent_field k) x b)`]
        RING_SUM_SUBFIELD_GENERATED) THEN
      ASM_REWRITE_TAC[FINITE_NUMSEG] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[RING_SUM];
      DISCH_TAC THEN ASM_SIMP_TAC[RING_OF_INT_0] THEN
      MP_TAC(ISPEC `k:A ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_0 o CONJUNCT1) THEN
      DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[SUBFIELD_GENERATED] THEN
      ASM_SIMP_TAC[RING_MUL_LZERO; RING_POW; RING_SUM_0]];
    SIMP_TAC[]]);;

(* -------------------------------------------------------------------------- *)
(* LAURENT_QEXPAND_JQ_IN_ADJOIN_PRIMES: for d nonzero and distinct primes l,  *)
(* l', the q-expansion j(q^d) lies in the subfield of Q((q)) generated over   *)
(* the constants by j(q^(d l)), j(q^(d l')) and j(q^(d l l')). Local steps:   *)
(* the slot root sets of the two specialized modular polynomials meet only in *)
(* j(q^d) (QH_SLOT_MEET), the specialized polynomials are separable and split *)
(* (QH_SLOT_SEP, QH_SLOT_ROOTS, over a field with a primitive l l'-th root of *)
(* unity), so the unique common root lies over the base field                 *)
(* (POLY_UNIQUE_COMMON_ROOT_IN_BASE) and descends by injectivity of the       *)
(* coefficient map (QH_JQ_ADJOIN_CORE).                                       *)
(* -------------------------------------------------------------------------- *)

the_interface := modcurve_jqprimeadjoin_saved_interface;;
