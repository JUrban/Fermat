(* ========================================================================= *)
(* Finiteness of the q-expansion function field over the residue field.      *)
(* For a field L with an algebra map from Q, a valuation subring v of L      *)
(* and a reduction red of v onto a field kk with kernel the nonunits of      *)
(* v, independence over kk(j) lifts through the Gauss ring W of the base     *)
(* change FF (FLT/qexpresfield_gauss.ml) to independence over L(j); so the   *)
(* q-expansion function field of G over kk is finite over kk(j) with degree  *)
(* at most [FF : L(j)], and at the residue field of v this gives the         *)
(* transcendence and finiteness theorem.                                     *)
(*                                                                           *)
(* Two general lemmas: transcendence of j over the constants; lifting        *)
(* independence through a reduction.                                         *)
(*                                                                           *)
(* No new definitions, overloads or infix. Numeral priority: num, pinned     *)
(* after the needs; prioritize_real at the end and the interface is          *)
(* restored as the last line.                                                *)
(* ========================================================================= *)

let qexpresfield_fin_saved_interface = !the_interface;;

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
needs "Multivariate/lpspaces.ml";;
needs "100/green.ml";;
needs "FLT/qexpresfield_int.ml";;
needs "FLT/modcurve_charpred.ml";;
needs "FLT/qexpresfield_gauss.ml";;
needs "FLT/jonetorsion.ml";;
needs "FLT/curveresidue.ml";;
type_invention_error := true;;

prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The q-expansion of j is transcendental over the constants in the          *)
(* q-expansion function field of G over any field.                           *)
(* ------------------------------------------------------------------------- *)

let QEXP_FUNCTION_FIELD_C_MODULAR_JQ_TRANSCENDENTAL = prove
 (`!(L:B ring) G.
        field L /\ G SUBSET group_carrier modular_group
        ==> transcendental_over (L,qexp_function_field_c L G) (laurent_const L)
              (modular_jq L)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[transcendental_over] THEN CONJ_TAC THENL
   [REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
    ASM_SIMP_TAC[MODULAR_JQ; IN_UNION; MODULAR_JQ_IN_INT_FORM_RATIOS_C];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`L:B ring`; `G:mat2->bool`; `modular_jq (L:B ring)`]
    QEXP_FUNCTION_FIELD_C_ALGEBRAIC_CONST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `c:B` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPEC `L:B ring` MODULAR_JQ_TRANSCENDENTAL) THEN
  ASM_REWRITE_TAC[transcendental_over] THEN
  MP_TAC(ISPECL [`laurent_const (L:B ring)`; `L:B ring`; `laurent_field(L:B
    ring)`;
                 `c:B`] ALGEBRAIC_OVER_IMAGE_GEN) THEN
  MP_TAC(ISPEC `L:B ring` LAURENT_CONST) THEN
  ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING]);;

(* ------------------------------------------------------------------------- *)
(* For G of finite index in SL2(Z) with T in G, the base change FF of the    *)
(* q-expansion function field of G is a finite extension of L(j).            *)
(* ------------------------------------------------------------------------- *)

let FINITE_EXTENSION_ADJOIN_MODULAR_JQ_LAURENT_BASE_CHANGE =
  let xf_fext = prove
 (`!(k:A ring) G.
        field k
        ==> field_extension (k,qexp_function_field_c k G) (laurent_const k)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(qexp_function_field_c (k:A ring) G)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[QEXP_FUNCTION_FIELD_C; FIELD_SUBFIELD_GENERATED;
                 LAURENT_FIELD];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[field_extension] THEN
  MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
  ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING; QEXP_FUNCTION_FIELD_C_CONST_HOM]) in
  prove
   (`!(L:B ring) (h:real->B) G.
        field L /\ ring_homomorphism(rational_field,L) h /\
        G subgroup_of modular_group /\
        (?s. FINITE s /\ s SUBSET group_carrier modular_group /\
             !g. g IN group_carrier modular_group
                 ==> ?x. x IN s /\
                     ring_matrix_mul integer_ring g (mat2_adj x) IN G) /\
        sl2_t IN G
        ==> finite_extension
             (subfield_generated
               (laurent_base_change (rational_field,L) h
                  (qexp_function_field_c rational_field G))
               (modular_jq L INSERT IMAGE (laurent_const L) (ring_carrier L)),
              laurent_base_change (rational_field,L) h
                (qexp_function_field_c rational_field G)) I`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun th -> ASSUME_TAC th THEN STRIP_ASSUME_TAC th) THEN
    MP_TAC(ISPECL [`L:B ring`; `h:real->B`; `G:mat2->bool`]
      JONE_ES_EXISTS_TRANSCENDENTAL_FINITE_DIMENSIONAL_LAURENT_BASE_CHANGE) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `laurent_base_change (rational_field,L:B ring) h
        (qexp_function_field_c rational_field G) =
      qexp_function_field_c L G`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:(((1->num)->B)#((1->num)->B)->bool)`
      STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC FUNCTION_FIELD_FINITE_TRANSCENDENTAL THEN
    EXISTS_TAC `x:(((1->num)->B)#((1->num)->B)->bool)` THEN
      ASM_SIMP_TAC[xf_fext] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[transcendental_over]; ALL_TAC] THEN
    MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_MODULAR_JQ_TRANSCENDENTAL THEN
      ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `G subgroup_of modular_group` THEN
    SIMP_TAC[subgroup_of; SL2Z_GROUP]);;

(* ------------------------------------------------------------------------- *)
(* A polynomial G over a subring A0 of L, evaluated at j, has integral       *)
(* coefficients; its coefficient image under r is the evaluation of          *)
(* r o G at the j over k, and that series is nonzero when some               *)
(* coefficient of G has nonzero image.                                       *)
(* ------------------------------------------------------------------------- *)

let LAURENT_COEFFMAP_POLY_EXTEND_JQ_NONZERO = prove
 (`!(L:A ring) (k:B ring) (A0:A->bool) (r:A->B) G.
     field L /\ field k /\ A0 subring_of L /\
     ring_homomorphism(subring_generated L A0,k) r /\
     G IN ring_carrier(poly_ring (subring_generated L A0) (:1)) /\
     (?m. ~(r (G m) = ring_0 k))
     ==> poly_extend(subring_generated L A0,laurent_field L) (laurent_const L)
           (\u. modular_jq L) G IN laurent_integral_coeffs L A0 /\
         laurent_coeffmap (L,k) r
           (poly_extend(subring_generated L A0,laurent_field L)
              (laurent_const L) (\u. modular_jq L) G) =
         poly_extend(k,laurent_field k) (laurent_const k)
           (\u. modular_jq k) (r o G) /\
         ~(poly_extend(k,laurent_field k) (laurent_const k)
             (\u. modular_jq k) (r o G) = ring_0 (laurent_field k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field(laurent_field (L:A ring)) /\ field(laurent_field (k:B ring)) /\
    ring_homomorphism(subring_generated L (A0:A->bool),laurent_field L)
      (laurent_const L) /\
    laurent_integral_coeffs L A0 subring_of laurent_field L /\
    ring_homomorphism
     (subring_generated (laurent_field L) (laurent_integral_coeffs L A0),
      laurent_field k) (laurent_coeffmap (L,k) (r:A->B)) /\
    modular_jq (L:A ring) IN laurent_integral_coeffs L A0`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[LAURENT_FIELD; LAURENT_INTEGRAL_COEFFS_SUBRING;
                 LAURENT_COEFFMAP_INTEGRAL_HOMOMORPHISM] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBRING_GENERATED THEN
      ASM_SIMP_TAC[LAURENT_CONST];
      ALL_TAC] THEN
    ASM_SIMP_TAC[LAURENT_INTEGRAL_COEFFS; IN_ELIM_THM; MODULAR_JQ] THEN
    GEN_TAC THEN COND_CASES_TAC THEN ASM_SMT_TAC[IN_SUBRING_INT;
        IN_SUBRING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier(subring_generated (L:A ring) A0)
        ==> laurent_const L c IN laurent_integral_coeffs L A0`
  ASSUME_TAC THENL
   [X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(c:A) IN A0 /\ c IN ring_carrier L` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[CARRIER_SUBRING_GENERATED_SUBRING; SUBRING_OF_IMP_SUBSET;
                    SUBSET];
      ALL_TAC] THEN
    ASM_SIMP_TAC[LAURENT_INTEGRAL_COEFFS; IN_ELIM_THM; LAURENT_CONST] THEN
    GEN_TAC THEN COND_CASES_TAC THEN ASM_SMT_TAC[IN_SUBRING_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subring_generated (L:A ring) (A0:A->bool)`; `laurent_field (L:A ring)`;
    `laurent_integral_coeffs (L:A ring) A0`; `laurent_field (L:A ring)`;
    `laurent_const (L:A ring)`;
    `\x:((1->num)->A)#((1->num)->A)->bool. x`; `(:1)`;
    `\u:1. modular_jq (L:A ring)`; `G:(1->num)->A`]
   POLY_EXTEND_SUBRING_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_INCLUSION] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`subring_generated (L:A ring) (A0:A->bool)`; `laurent_field (L:A ring)`;
    `laurent_integral_coeffs (L:A ring) A0`; `laurent_field (k:B ring)`;
    `laurent_const (L:A ring)`; `laurent_coeffmap (L:A ring,k:B ring) r`;
    `(:1)`; `\u:1. modular_jq (L:A ring)`; `G:(1->num)->A`]
   POLY_EXTEND_SUBRING_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o last o CONJUNCTS) THEN
  SUBGOAL_THEN
   `laurent_coeffmap (L,k) (r:A->B) o (\u:1. modular_jq L) =
    (\u:1. modular_jq k)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`L:A ring`; `k:B ring`; `A0:A->bool`; `r:A->B`]
      MODULAR_JQ_COEFFMAP_INTEGRAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[o_DEF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_extend(subring_generated L A0,laurent_field k)
      (laurent_coeffmap (L,k) r o laurent_const L)
      (\u:1. modular_jq k) G =
    poly_extend(subring_generated (L:A ring) (A0:A->bool),laurent_field k)
      (laurent_const k o (r:A->B))
      (\u:1. modular_jq (k:B ring)) (G:(1->num)->A)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC POLY_EXTEND_EQ THEN EXISTS_TAC `(:1)` THEN
    ASM_REWRITE_TAC[o_THM] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[MODULAR_JQ; LAURENT_FIELD]; ALL_TAC] THEN
    X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    MATCH_MP_TAC LAURENT_COEFFMAP_INTEGRAL_CONST THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subring_generated (L:A ring) (A0:A->bool)`; `k:B ring`;
    `laurent_field (k:B ring)`; `r:A->B`; `laurent_const (k:B ring)`;
    `\u:1. modular_jq (k:B ring)`;
    `G:(1->num)->A`] POLY_EXTEND_COMPOSE_COEFFS) THEN
  ASM_SIMP_TAC[LAURENT_CONST] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(r:A->B) o (G:(1->num)->A) IN ring_carrier(poly_ring k (:1)) /\
    ~(r o G = ring_0(poly_ring k (:1)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC IN_RING_POLYNOMIAL_CARRIER_COMPOSE THEN
      EXISTS_TAC `subring_generated (L:A ring) (A0:A->bool)` THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[POLY_RING; POLY_0; FUN_EQ_THM; o_THM] THEN
      ASM_MESON_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPEC `k:B ring` MODULAR_JQ_TRANSCENDENTAL) THEN
  ASM_REWRITE_TAC[transcendental_over; algebraic_over] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Setting: L a field with an algebra map h from Q, v a valuation subring    *)
(* of L, red a ring homomorphism from v onto a field kk whose kernel is      *)
(* the set of nonunits of v; FF the base change to L((q)) of the             *)
(* q-expansion function field of G over Q, W its Gauss ring.                 *)
(* The reduction maps the elements of the Gauss ring W that lie in           *)
(* L(j) into kk(j).                                                          *)
(* ------------------------------------------------------------------------- *)

let RED_LOC_ADJOIN_MODULAR_JQ_GAUSS_QEXP_FUNCTION_FIELD_C =
  let xf_lfe = prove
 (`!k:A ring.
        field k ==> field_extension (k,laurent_field k) (laurent_const k)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LAURENT_CONST) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LAURENT_FIELD) THEN
  ASM_REWRITE_TAC[field_extension; ring_monomorphism] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `laurent_coeff (k:A ring) (&0:int)`) THEN
  ASM_SIMP_TAC[]) in
  let xf_gens = prove
 (`!(k:A ring) G.
        field k /\ G SUBSET group_carrier modular_group
        ==> modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k)
            SUBSET ring_carrier(qexp_function_field_c k G)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LAURENT_CONST) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MODULAR_JQ) THEN
  REWRITE_TAC[INSERT_SUBSET; SUBSET; FORALL_IN_IMAGE; QEXP_FUNCTION_FIELD_C]
    THEN
  CONJ_TAC THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
  ASM_SIMP_TAC[IN_UNION; MODULAR_JQ_IN_INT_FORM_RATIOS_C; FUN_IN_IMAGE]) in
  let xf_pmc = prove
 (`!(k:A ring) a p.
        field k /\ a IN ring_carrier k /\ p IN ring_carrier(poly_ring k (:1))
        ==> poly_mul k (poly_const k a) p IN ring_carrier(poly_ring k (:1)) /\
            poly_extend(k,laurent_field k) (laurent_const k)
              (\u. modular_jq k) p IN ring_carrier(laurent_field k) /\
            poly_extend(k,laurent_field k) (laurent_const k)
              (\u. modular_jq k) (poly_mul k (poly_const k a) p) =
            ring_mul (laurent_field k) (laurent_const k a)
              (poly_extend(k,laurent_field k) (laurent_const k)
                 (\u. modular_jq k) p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LAURENT_CONST) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MODULAR_JQ) THEN
  SUBGOAL_THEN
   `ring_homomorphism(poly_ring k (:1),laurent_field k)
      (poly_extend(k,laurent_field k) (laurent_const k)
         (\u:1. modular_jq (k:A ring)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `poly_const k (a:A) IN ring_carrier(poly_ring k (:1))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[POLY_RING_CLAUSES; IN_ELIM_THM; RING_POLYNOMIAL_CONST;
                    SUBSET_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_mul k (poly_const k (a:A)) p =
    ring_mul (poly_ring k (:1)) (poly_const k a) p`
  SUBST1_TAC THENL [REWRITE_TAC[POLY_RING_CLAUSES]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL (ASSUME
   `ring_homomorphism(poly_ring k (:1),laurent_field k)
      (poly_extend(k,laurent_field k) (laurent_const k)
         (\u:1. modular_jq (k:A ring)))`)) THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[th; POLY_EXTEND_CONST])) in
  let xf_prim = prove
 (`!(L:B ring) (kk:C ring) v (red:B->C) p.
     valuation_subring L v /\ field kk /\
     ring_homomorphism(subring_generated L v,kk) red /\
     (!a. a IN v ==> (red a = ring_0 kk <=> ~ring_unit (subring_generated L
       v) a)) /\
     p IN ring_carrier(poly_ring L (:1)) /\ ~(p = poly_0 L)
     ==> ?c p0. c IN ring_carrier L /\ ~(c = ring_0 L) /\
                p0 IN ring_carrier(poly_ring (subring_generated L v) (:1)) /\
                poly_extend(L,laurent_field L) (laurent_const L)
                  (\u. modular_jq L) p =
                ring_mul (laurent_field L) (laurent_const L c)
                  (poly_extend(subring_generated L v,laurent_field L)
                     (laurent_const L) (\u. modular_jq L) p0) /\
                poly_extend(subring_generated L v,laurent_field L)
                  (laurent_const L) (\u. modular_jq L) p0
                IN laurent_integral_coeffs L v /\
                laurent_coeffmap (L,kk) red
                  (poly_extend(subring_generated L v,laurent_field L)
                     (laurent_const L) (\u. modular_jq L) p0) =
                poly_extend(kk,laurent_field kk) (laurent_const kk)
                  (\u. modular_jq kk) (red o p0) /\
                ~(poly_extend(kk,laurent_field kk) (laurent_const kk)
                    (\u. modular_jq kk) (red o p0) =
                  ring_0(laurent_field kk))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(L:B ring) /\ (v:B->bool) subring_of L` STRIP_ASSUME_TAC
  THENL [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  MP_TAC(ISPECL [`L:B ring`; `v:B->bool`; `{x | x IN v /\ (x = ring_0 L \/
    ~(ring_inv L x IN v))}:B->bool`]
    VALUATION_SUBRING_MAXIMAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`L:B ring`; `v:B->bool`; `{x | x IN v /\ (x = ring_0 L \/
    ~(ring_inv L x IN v))}:B->bool`; `p:(1->num)->B`]
    VALUATION_SUBRING_POLY_PRIMITIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:B` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_TAC `i:num`))))) THEN
  MAP_EVERY EXISTS_TAC [`c:B`; `poly_mul L (poly_const L (ring_inv L c))
    (p:(1->num)->B)`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!m. (poly_mul L (poly_const L (ring_inv L c)) (p:(1->num)->
    B)) m IN v` ASSUME_TAC THENL
   [UNDISCH_TAC
     `(poly_mul L (poly_const L (ring_inv L c)) (p:(1->num)->B)) IN
       ring_carrier(poly_ring (subring_generated L v) (:1))` THEN
    ASM_SIMP_TAC[POLY_RING_CLAUSES; IN_ELIM_THM; ring_polynomial;
                 ring_powerseries; CARRIER_SUBRING_GENERATED_SUBRING] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`L:B ring`; `kk:C ring`; `v:B->bool`; `red:B->C`; `poly_mul
    L (poly_const L (ring_inv L c)) (p:(1->num)->B)`]
    LAURENT_COEFFMAP_POLY_EXTEND_JQ_NONZERO) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXISTS_TAC `(\u:1. (i:num))` THEN
    UNDISCH_TAC `~(coeff (i:num) (poly_mul L (poly_const L (ring_inv L c))
      (p:(1->num)->B)) IN {x | x IN v /\ (x = ring_0 L \/ ~(ring_inv L x IN
        v))})` THEN
    REWRITE_TAC[coeff; IN_ELIM_THM] THEN
    ASM_SMT_TAC[RING_UNIT_SUBRING_OF_FIELD];
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[POLY_EXTEND_FROM_SUBRING_GENERATED] THEN
  MP_TAC(ISPECL [`L:B ring`; `ring_inv L (c:B)`; `p:(1->num)->B`] xf_pmc) THEN
  ASM_SIMP_TAC[RING_INV] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC `L:B ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> let hom = CONJUNCT1 th in
    MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL hom) THEN
    MP_TAC(MATCH_MP RING_HOMOMORPHISM_1 hom) THEN
    ASSUME_TAC(CONJUNCT1(CONJUNCT2 th))) THEN
  REPEAT DISCH_TAC THEN ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV] THEN
  SUBGOAL_THEN
   `ring_mul (laurent_field L) (laurent_const L c)
      (laurent_const L (ring_inv L (c:B))) = ring_1 (laurent_field L)`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS `laurent_const L (ring_mul L c (ring_inv L (c:B)))` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[RING_INV];
      ASM_SIMP_TAC[FIELD_MUL_RINV]];
    ASM_SIMP_TAC[RING_MUL_LID]]) in
  let xf_rr1 = RING_RULE
 `!(r:A ring) g q0 p0 xs ys xr.
    ring_mul r ys xs = ring_1 r /\
    ring_mul r g (ring_mul r xs q0) = ring_mul r xr p0
    ==> ring_mul r g q0 = ring_mul r (ring_mul r xr ys) p0`
  and xf_rr2 = RING_RULE
 `!(r:A ring) z d e. ring_mul r e d = ring_1 r
    ==> ring_mul r (ring_mul r z e) d = z`
  and xf_rr3 = RING_RULE
 `!(r:A ring) g gi q0 p0 x y.
    ring_mul r gi g = ring_1 r /\ ring_mul r y x = ring_1 r /\
    ring_mul r g q0 = ring_mul r x p0
    ==> ring_mul r gi p0 = ring_mul r y q0` in
  prove
   (`!(L:B ring) (h:real->B) v (kk:C ring) (red:B->C) G g.
     ring_homomorphism(rational_field,L) h /\
     valuation_subring L v /\ field kk /\
     ring_homomorphism(subring_generated L v,kk) red /\
     (!a. a IN v ==> (red a = ring_0 kk <=> ~ring_unit (subring_generated L
       v) a)) /\
     G SUBSET group_carrier modular_group /\
     g IN ring_carrier
           (subfield_generated
             (laurent_base_change (rational_field,L) h
               (qexp_function_field_c rational_field G))
             (modular_jq L INSERT IMAGE (laurent_const L) (ring_carrier L))) /\
     g IN laurent_localized_at_ker (L,kk) red (laurent_integral_coeffs L v)
     ==> laurent_red_loc (L,kk) red (laurent_integral_coeffs L v) g IN
         ring_carrier
          (subfield_generated (qexp_function_field_c kk G)
            (modular_jq kk INSERT IMAGE (laurent_const kk)
               (ring_carrier kk)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `field(L:B ring) /\ (v:B->bool) subring_of L` STRIP_ASSUME_TAC
    THENL [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
    SUBGOAL_THEN `field(laurent_field(L:B ring)) /\ field(laurent_field(kk:C
      ring))` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[LAURENT_FIELD]; ALL_TAC] THEN
    MP_TAC(ISPECL [`L:B ring`; `h:real->B`; `v:B->bool`; `kk:C ring`;
                   `red:B->C`; `G:mat2->bool`]
      GAUSS_QEXP_FUNCTION_FIELD_C_RED_LOC_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`L:B ring`; `h:real->B`; `v:B->bool`; `kk:C ring`;
                   `red:B->C`; `G:mat2->bool`]
      VALUATION_SUBRING_GAUSS_QEXP_FUNCTION_FIELD_C) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`L:B ring`; `h:real->B`; `G:mat2->bool`]
      LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
    MP_TAC(ISPECL [`L:B ring`; `G:mat2->bool`] xf_gens) THEN
    MP_TAC(ISPECL [`kk:C ring`; `G:mat2->bool`] xf_gens) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `(g:((1->num)->B)#((1->num)->B)->bool) IN
      ring_carrier(qexp_function_field_c (L:B ring) G)` ASSUME_TAC THENL
     [MATCH_MP_TAC(REWRITE_RULE[SUBSET]
       RING_CARRIER_SUBFIELD_GENERATED_SUBSET) THEN
      EXISTS_TAC `modular_jq L INSERT IMAGE (laurent_const L) (ring_carrier
        (L:B ring))` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `subfield_generated (qexp_function_field_c (L:B ring) G) (modular_jq L
       INSERT IMAGE (laurent_const L) (ring_carrier (L:B ring))) =
         subfield_generated (laurent_field(L:B ring)) (modular_jq L INSERT
           IMAGE (laurent_const L) (ring_carrier (L:B ring))) /\
      subfield_generated (qexp_function_field_c (kk:C ring) G) (modular_jq kk
        INSERT IMAGE (laurent_const kk) (ring_carrier (kk:C ring))) =
      subfield_generated (laurent_field(kk:C ring)) (modular_jq kk INSERT
        IMAGE (laurent_const kk) (ring_carrier (kk:C ring)))`
    (CONJUNCTS_THEN (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN
                               REWRITE_TAC[th])) THENL
     [CONJ_TAC THEN REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
      MATCH_MP_TAC SUBFIELD_GENERATED_IDEMPOT_GEN THEN
      ASM_REWRITE_TAC[GSYM QEXP_FUNCTION_FIELD_C];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`laurent_const (L:B ring)`; `L:B ring`; `laurent_field(L:B
      ring)`;
                   `modular_jq (L:B ring)`; `g:((1->num)->B)#((1->num)->B)->
                     bool`]
      SUBFIELD_GENERATED_INSERT_FRACTIONS) THEN
    ASM_SIMP_TAC[xf_lfe; MODULAR_JQ] THEN
    DISCH_THEN(X_CHOOSE_THEN `p:(1->num)->B`
     (X_CHOOSE_THEN `q:(1->num)->B` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `(g:((1->num)->B)#((1->num)->B)->bool) IN
      ring_carrier(laurent_field(L:B ring))` ASSUME_TAC THENL
     [UNDISCH_TAC `(g:((1->num)->B)#((1->num)->B)->bool) IN
       laurent_localized_at_ker (L,kk) (red:B->C) (laurent_integral_coeffs L
         v)` THEN
      SIMP_TAC[LAURENT_LOCALIZED_AT_KER; IN_ELIM_THM];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`L:B ring`; `v:B->bool`] LAURENT_INTEGRAL_COEFFS_SUBRING)
      THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`L:B ring`; `kk:C ring`; `v:B->bool`; `red:B->C`]
      LAURENT_COEFFMAP_INTEGRAL_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun hom -> MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL hom) THEN
                          MP_TAC(MATCH_MP RING_HOMOMORPHISM_1 hom) THEN
                          MP_TAC(MATCH_MP RING_HOMOMORPHISM_0 hom) THEN
                          MP_TAC(MATCH_MP (REWRITE_RULE[IMP_CONJ]
                            RING_HOMOMORPHISM_IN_CARRIER) hom)) THEN
    ASM_SIMP_TAC[CONJUNCT2 SUBRING_GENERATED; CARRIER_SUBRING_GENERATED_SUBRING]
    THEN
    REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `!f r s y. f IN laurent_localized_at_ker (L,kk) (red:B->C)
      (laurent_integral_coeffs L v) /\ r IN laurent_integral_coeffs (L:B
        ring) v /\ s IN laurent_integral_coeffs (L:B ring) v /\
          ~(laurent_coeffmap (L,kk) (red:B->C) s = ring_0(laurent_field(kk:C
            ring))) /\ ring_mul (laurent_field(L:B ring)) f s = r /\ y IN
              ring_carrier(laurent_field(kk:C ring)) /\ ring_mul
                (laurent_field(kk:C ring)) y (laurent_coeffmap (L,kk) (red:B->
                  C) s) = laurent_coeffmap (L,kk) (red:B->C) r ==>
                    laurent_red_loc (L,kk) (red:B->C)
                      (laurent_integral_coeffs L v) f = y` ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`L:B ring`; `kk:C ring`; `v:B->bool`; `red:B->C`;
        `laurent_integral_coeffs (L:B ring) v`;
                     `f:((1->num)->B)#((1->num)->B)->bool`]
                       LAURENT_RED_LOC_UNIQUE) THEN
      ASM_REWRITE_TAC[SUBSET_REFL] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT2)
        THEN
      MAP_EVERY EXISTS_TAC [`r:((1->num)->B)#((1->num)->B)->bool`; `s:((1->
        num)->B)#((1->num)->B)->bool`] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPEC `L:B ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> let hom = CONJUNCT1 th in
      MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL hom) THEN
      MP_TAC(MATCH_MP RING_HOMOMORPHISM_1 hom) THEN
      ASSUME_TAC(CONJUNCT1(CONJUNCT2 th))) THEN
    REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `!a. a IN v ==> laurent_const L a IN laurent_integral_coeffs
      (L:B ring) v` ASSUME_TAC THENL
     [X_GEN_TAC `a:B` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(a:B) IN ring_carrier L` ASSUME_TAC THENL
       [ASM_SMT_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
      REWRITE_TAC[LAURENT_INTEGRAL_COEFFS; IN_ELIM_THM] THEN
      MP_TAC(ISPEC `L:B ring` LAURENT_CONST) THEN ASM_SIMP_TAC[] THEN
      DISCH_TAC THEN GEN_TAC THEN COND_CASES_TAC THEN
      ASM_SMT_TAC[IN_SUBRING_0];
      ALL_TAC] THEN
    ASM_CASES_TAC `g = ring_0(laurent_field(L:B ring))` THENL
     [SUBGOAL_THEN `laurent_red_loc (L,kk) (red:B->C)
       (laurent_integral_coeffs L v) g = ring_0(laurent_field(kk:C ring))`
         SUBST1_TAC THENL
       [MATCH_MP_TAC(ASSUME `!f r s y. f IN laurent_localized_at_ker (L,kk)
         (red:B->C) (laurent_integral_coeffs L v) /\ r IN
           laurent_integral_coeffs (L:B ring) v /\ s IN
             laurent_integral_coeffs (L:B ring) v /\ ~(laurent_coeffmap
               (L,kk) (red:B->C) s = ring_0(laurent_field(kk:C ring))) /\
                 ring_mul (laurent_field(L:B ring)) f s = r /\ y IN
                   ring_carrier(laurent_field(kk:C ring)) /\ ring_mul
                     (laurent_field(kk:C ring)) y (laurent_coeffmap (L,kk)
                       (red:B->C) s) = laurent_coeffmap (L,kk) (red:B->C) r
                         ==> laurent_red_loc (L,kk) (red:B->C)
                           (laurent_integral_coeffs L v) f = y`) THEN
        MAP_EVERY EXISTS_TAC [`ring_0(laurent_field(L:B ring))`;
          `ring_1(laurent_field(L:B ring))`] THEN
        ASM_SIMP_TAC[IN_SUBRING_0; IN_SUBRING_1; RING_0; RING_1;
                     RING_MUL_LZERO; RING_MUL_RID; FIELD_NONTRIVIAL];
        MP_TAC(ISPEC `subfield_generated (laurent_field(kk:C ring))
          (modular_jq kk INSERT IMAGE (laurent_const kk) (ring_carrier (kk:C
            ring)))` RING_0) THEN
        REWRITE_TAC[SUBFIELD_GENERATED]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`L:B ring`; `ring_1 (L:B ring)`; `p:(1->num)->B`] xf_pmc)
      THEN
    MP_TAC(ISPECL [`L:B ring`; `ring_1 (L:B ring)`; `q:(1->num)->B`] xf_pmc)
      THEN
    ASM_SIMP_TAC[RING_1] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `~((p:(1->num)->B) = poly_0 L) /\ ~((q:(1->num)->B) = poly_0
      L)`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`L:B ring`; `laurent_field(L:B ring)`; `laurent_const
       (L:B ring)`;
                     `\u:1. modular_jq (L:B ring)`] POLY_EXTEND_0) THEN
      ASM_SIMP_TAC[LAURENT_CONST] THEN DISCH_THEN(fun pz ->
        CONJ_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
        RULE_ASSUM_TAC(REWRITE_RULE[pz])) THEN
      TRY(FIRST_ASSUM CONTR_TAC) THEN
      MP_TAC(ISPECL [`laurent_field(L:B ring)`; `g:((1->num)->B)#((1->num)->
        B)->bool`; `poly_extend(L,laurent_field L) (laurent_const L) (\u:1.
          modular_jq (L:B ring)) q`] FIELD_MUL_EQ_0) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`L:B ring`; `kk:C ring`; `v:B->bool`; `red:B->C`;
                   `p:(1->num)->B`] xf_prim) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `cr:B` (X_CHOOSE_THEN `p0:(1->num)->B`
      STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL [`L:B ring`; `kk:C ring`; `v:B->bool`; `red:B->C`;
                   `q:(1->num)->B`] xf_prim) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `cs:B` (X_CHOOSE_THEN `q0:(1->num)->B`
      STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `poly_extend(subring_generated (L:B ring) v,laurent_field L)
      (laurent_const L) (\u:1. modular_jq L) p0 IN
        ring_carrier(laurent_field(L:B ring)) /\
          poly_extend(subring_generated (L:B ring) v,laurent_field L)
            (laurent_const L) (\u:1. modular_jq L) q0 IN
              ring_carrier(laurent_field(L:B ring))`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul (laurent_field(L:B ring)) g (poly_extend(subring_generated
       (L:B ring) v,laurent_field L) (laurent_const L) (\u:1. modular_jq L)
         q0) =
      ring_mul (laurent_field(L:B ring)) (laurent_const L (ring_mul L cr
        (ring_inv L cs)))
        (poly_extend(subring_generated (L:B ring) v,laurent_field L)
          (laurent_const L) (\u:1. modular_jq L) p0)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`laurent_field(L:B ring)`; `g:((1->num)->B)#((1->num)->
       B)->bool`; `poly_extend(subring_generated (L:B ring) v,laurent_field
         L) (laurent_const L) (\u:1. modular_jq L) q0`;
           `poly_extend(subring_generated (L:B ring) v,laurent_field L)
             (laurent_const L) (\u:1. modular_jq L) p0`; `laurent_const L
               (cs:B)`;
                     `laurent_const L (ring_inv L (cs:B))`;
                     `laurent_const L (cr:B)`] xf_rr1) THEN
      ASM_SIMP_TAC[RING_INV; RING_MUL] THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [TRANS_TAC EQ_TRANS
           `laurent_const (L:B ring) (ring_mul L (ring_inv L (cs:B)) cs)` THEN
          CONJ_TAC THENL
           [CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
            ASM_SIMP_TAC[RING_INV];
            ASM_SIMP_TAC[FIELD_MUL_LINV]];
          UNDISCH_TAC `ring_mul (laurent_field(L:B ring)) g
            (poly_extend(L,laurent_field L) (laurent_const L) (\u:1.
              modular_jq (L:B ring)) q) = poly_extend(L,laurent_field L)
                (laurent_const L) (\u:1. modular_jq (L:B ring)) p` THEN
                  ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(red:B->C) o (p0:(1->num)->B) IN ring_carrier(poly_ring kk (:1)) /\
      (red:B->C) o (q0:(1->num)->B) IN ring_carrier(poly_ring kk (:1))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC IN_RING_POLYNOMIAL_CARRIER_COMPOSE THEN
      EXISTS_TAC `subring_generated (L:B ring) v` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`kk:C ring`; `ring_1 (kk:C ring)`; `(red:B->C) o (p0:(1->
      num)->B)`] xf_pmc) THEN
    MP_TAC(ISPECL [`kk:C ring`; `ring_1 (kk:C ring)`; `(red:B->C) o (q0:(1->
      num)->B)`] xf_pmc) THEN
    ASM_SIMP_TAC[RING_1] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPEC `kk:C ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th ->
      ASSUME_TAC(MATCH_MP RING_HOMOMORPHISM_0 (CONJUNCT1 th)) THEN
      ASSUME_TAC(CONJUNCT1(CONJUNCT2 th))) THEN
    ASM_CASES_TAC `(ring_mul (L:B ring) cr (ring_inv L cs)) IN (v:B->bool)`
      THENL
     [SUBGOAL_THEN `(red:B->C) ((ring_mul (L:B ring) cr (ring_inv L cs))) IN
       ring_carrier kk` ASSUME_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `subring_generated (L:B ring) v` THEN
        ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`kk:C ring`; `(red:B->C) ((ring_mul (L:B ring) cr
        (ring_inv L cs)))`; `(red:B->C) o (p0:(1->num)->B)`] xf_pmc) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`L:B ring`; `kk:C ring`; `v:B->bool`; `red:B->C`;
        `(ring_mul (L:B ring) cr (ring_inv L cs))`]
        LAURENT_COEFFMAP_INTEGRAL_CONST) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `laurent_red_loc (L,kk) (red:B->C) (laurent_integral_coeffs L v) g =
         ring_mul (laurent_field(kk:C ring))
                (ring_mul (laurent_field(kk:C ring)) (laurent_const kk
                  ((red:B->C) ((ring_mul (L:B ring) cr (ring_inv L cs)))))
                   (poly_extend(kk,laurent_field kk) (laurent_const kk)
                     (\u:1. modular_jq (kk:C ring)) (red o p0)))
                (ring_inv (laurent_field(kk:C ring))
                  (poly_extend(kk,laurent_field kk) (laurent_const kk) (\u:1.
                    modular_jq (kk:C ring)) (red o q0)))`
      SUBST1_TAC THENL
       [MATCH_MP_TAC(ASSUME `!f r s y. f IN laurent_localized_at_ker (L,kk)
         (red:B->C) (laurent_integral_coeffs L v) /\ r IN
           laurent_integral_coeffs (L:B ring) v /\ s IN
             laurent_integral_coeffs (L:B ring) v /\ ~(laurent_coeffmap
               (L,kk) (red:B->C) s = ring_0(laurent_field(kk:C ring))) /\
                 ring_mul (laurent_field(L:B ring)) f s = r /\ y IN
                   ring_carrier(laurent_field(kk:C ring)) /\ ring_mul
                     (laurent_field(kk:C ring)) y (laurent_coeffmap (L,kk)
                       (red:B->C) s) = laurent_coeffmap (L,kk) (red:B->C) r
                         ==> laurent_red_loc (L,kk) (red:B->C)
                           (laurent_integral_coeffs L v) f = y`) THEN
        MAP_EVERY EXISTS_TAC
         [`ring_mul (laurent_field(L:B ring)) (laurent_const L ((ring_mul
           (L:B ring) cr (ring_inv L cs)))) (poly_extend(subring_generated
             (L:B ring) v,laurent_field L) (laurent_const L) (\u:1.
               modular_jq L) p0)`; `poly_extend(subring_generated (L:B ring)
                 v,laurent_field L) (laurent_const L) (\u:1. modular_jq L)
                   q0`] THEN
        ASM_SIMP_TAC[IN_SUBRING_MUL; RING_MUL; RING_INV] THEN
        MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] xf_rr2) THEN
        ASM_SIMP_TAC[RING_MUL; RING_INV; FIELD_MUL_LINV];
        ALL_TAC] THEN
      MATCH_MP_TAC POLY_EXTEND_QUOTIENT_IN_SUBFIELD_GENERATED THEN
      MAP_EVERY EXISTS_TAC
       [`poly_mul kk (poly_const kk ((red:B->C) ((ring_mul (L:B ring) cr
         (ring_inv L cs))))) ((red:B->C) o (p0:(1->num)->B))`;
        `(red:B->C) o (q0:(1->num)->B)`] THEN
      ASM_SIMP_TAC[xf_lfe; MODULAR_JQ; RING_MUL; RING_INV] THEN
      MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] xf_rr2) THEN
      ASM_SIMP_TAC[RING_MUL; RING_INV; FIELD_MUL_LINV];
      ALL_TAC] THEN
    SUBGOAL_THEN `(ring_mul (L:B ring) cr (ring_inv L cs)) IN ring_carrier L
      /\ ~((ring_mul (L:B ring) cr (ring_inv L cs)) = ring_0 L)`
        STRIP_ASSUME_TAC
    THENL [ASM_SIMP_TAC[RING_MUL; RING_INV; FIELD_MUL_EQ_0; FIELD_INV_EQ_0];
           ALL_TAC] THEN
    SUBGOAL_THEN `(ring_inv (L:B ring) ((ring_mul (L:B ring) cr (ring_inv L
      cs)))) IN (v:B->bool)` ASSUME_TAC THENL
     [UNDISCH_TAC `valuation_subring L (v:B->bool)` THEN
      REWRITE_TAC[valuation_subring] THEN
      DISCH_THEN(MP_TAC o SPEC `(ring_mul (L:B ring) cr (ring_inv L cs))` o
        CONJUNCT2 o CONJUNCT2) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(red:B->C) ((ring_inv (L:B ring) ((ring_mul (L:B ring) cr
      (ring_inv L cs))))) = ring_0 kk` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_UNIT_SUBRING_OF_FIELD] THEN
      ASM_SIMP_TAC[RING_INV_INV; FIELD_UNIT];
      ALL_TAC] THEN
    SUBGOAL_THEN `(ring_inv (laurent_field(L:B ring)) g) IN
      ring_carrier(laurent_field(L:B ring)) /\ ring_mul (laurent_field(L:B
        ring)) (ring_inv (laurent_field(L:B ring)) g) g =
          ring_1(laurent_field(L:B ring))`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_INV; FIELD_MUL_LINV]; ALL_TAC]
      THEN
    SUBGOAL_THEN
     `ring_mul (laurent_field(L:B ring)) (laurent_const L ((ring_inv (L:B
       ring) ((ring_mul (L:B ring) cr (ring_inv L cs)))))) (laurent_const L
         ((ring_mul (L:B ring) cr (ring_inv L cs)))) =
           ring_1(laurent_field(L:B ring))`
    ASSUME_TAC THENL
     [TRANS_TAC EQ_TRANS `laurent_const (L:B ring) (ring_mul L ((ring_inv
       (L:B ring) ((ring_mul (L:B ring) cr (ring_inv L cs))))) ((ring_mul
         (L:B ring) cr (ring_inv L cs))))` THEN
      CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_SIMP_TAC[RING_INV];
        ASM_SIMP_TAC[FIELD_MUL_LINV]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul (laurent_field(L:B ring)) (ring_inv (laurent_field(L:B ring))
       g) (poly_extend(subring_generated (L:B ring) v,laurent_field L)
         (laurent_const L) (\u:1. modular_jq L) p0) = ring_mul
           (laurent_field(L:B ring)) (laurent_const L ((ring_inv (L:B ring)
             ((ring_mul (L:B ring) cr (ring_inv L cs))))))
               (poly_extend(subring_generated (L:B ring) v,laurent_field L)
                 (laurent_const L) (\u:1. modular_jq L) q0)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] xf_rr3) THEN
      EXISTS_TAC `g:((1->num)->B)#((1->num)->B)->bool` THEN EXISTS_TAC
        `laurent_const L ((ring_mul (L:B ring) cr (ring_inv L cs)))` THEN
      ASM_SIMP_TAC[RING_INV];
      ALL_TAC] THEN
    SUBGOAL_THEN `(ring_inv (laurent_field(L:B ring)) g) IN
      laurent_localized_at_ker (L,kk) (red:B->C) (laurent_integral_coeffs L
        v)` ASSUME_TAC THENL
     [REWRITE_TAC[LAURENT_LOCALIZED_AT_KER; IN_ELIM_THM] THEN
       ASM_REWRITE_TAC[] THEN
      MAP_EVERY EXISTS_TAC
       [`ring_mul (laurent_field(L:B ring)) (laurent_const L ((ring_inv (L:B
         ring) ((ring_mul (L:B ring) cr (ring_inv L cs))))))
           (poly_extend(subring_generated (L:B ring) v,laurent_field L)
             (laurent_const L) (\u:1. modular_jq L) q0)`;
               `poly_extend(subring_generated (L:B ring) v,laurent_field L)
                 (laurent_const L) (\u:1. modular_jq L) p0`] THEN
      ASM_SIMP_TAC[IN_SUBRING_MUL];
      ALL_TAC] THEN
    SUBGOAL_THEN `(ring_inv (laurent_field(L:B ring)) g) IN
      ring_carrier(qexp_function_field_c (L:B ring) G)` ASSUME_TAC THENL
     [UNDISCH_TAC `(g:((1->num)->B)#((1->num)->B)->bool) IN
       ring_carrier(qexp_function_field_c (L:B ring) G)` THEN
      REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN DISCH_TAC THEN
      MATCH_MP_TAC RING_INV_IN_SUBFIELD_GENERATED THEN
      ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED];
      ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `F ==> p`) THEN
    SUBGOAL_THEN
     `laurent_red_loc (L,kk) (red:B->C) (laurent_integral_coeffs L v)
       (ring_inv (laurent_field(L:B ring)) g) = ring_0(laurent_field(kk:C
         ring)) <=>
      ~ring_unit (subring_generated (qexp_function_field_c (L:B ring) G)
        (ring_carrier(qexp_function_field_c (L:B ring) G) INTER
          laurent_localized_at_ker (L,kk) (red:B->C) (laurent_integral_coeffs
            L v))) (ring_inv (laurent_field(L:B ring)) g)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`L:B ring`; `h:real->B`; `v:B->bool`; `kk:C ring`;
                     `red:B->C`; `G:mat2->bool`; `(ring_inv
                       (laurent_field(L:B ring)) g)`]
        GAUSS_QEXP_FUNCTION_FIELD_C_RED_LOC_EQ_0) THEN
      ASM_SIMP_TAC[LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C; IN_INTER];
      ALL_TAC] THEN
    SUBGOAL_THEN `laurent_red_loc (L,kk) (red:B->C) (laurent_integral_coeffs
      L v) (ring_inv (laurent_field(L:B ring)) g) = ring_0(laurent_field(kk:C
        ring))` ASSUME_TAC THENL
     [MATCH_MP_TAC(ASSUME `!f r s y. f IN laurent_localized_at_ker (L,kk)
       (red:B->C) (laurent_integral_coeffs L v) /\ r IN
         laurent_integral_coeffs (L:B ring) v /\ s IN laurent_integral_coeffs
           (L:B ring) v /\ ~(laurent_coeffmap (L,kk) (red:B->C) s =
             ring_0(laurent_field(kk:C ring))) /\ ring_mul (laurent_field(L:B
               ring)) f s = r /\ y IN ring_carrier(laurent_field(kk:C ring))
                 /\ ring_mul (laurent_field(kk:C ring)) y (laurent_coeffmap
                   (L,kk) (red:B->C) s) = laurent_coeffmap (L,kk) (red:B->C)
                     r ==> laurent_red_loc (L,kk) (red:B->C)
                       (laurent_integral_coeffs L v) f = y`) THEN
      MAP_EVERY EXISTS_TAC
       [`ring_mul (laurent_field(L:B ring)) (laurent_const L ((ring_inv (L:B
         ring) ((ring_mul (L:B ring) cr (ring_inv L cs))))))
           (poly_extend(subring_generated (L:B ring) v,laurent_field L)
             (laurent_const L) (\u:1. modular_jq L) q0)`;
               `poly_extend(subring_generated (L:B ring) v,laurent_field L)
                 (laurent_const L) (\u:1. modular_jq L) p0`] THEN
      MP_TAC(ISPECL [`L:B ring`; `kk:C ring`; `v:B->bool`; `red:B->C`;
        `(ring_inv (L:B ring) ((ring_mul (L:B ring) cr (ring_inv L cs))))`]
        LAURENT_COEFFMAP_INTEGRAL_CONST) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      ASM_SIMP_TAC[IN_SUBRING_MUL; RING_0; RING_MUL_LZERO];
      ALL_TAC] THEN
    SUBGOAL_THEN `(ring_carrier(qexp_function_field_c (L:B ring) G) INTER
      laurent_localized_at_ker (L,kk) (red:B->C) (laurent_integral_coeffs L
        v)) subring_of qexp_function_field_c (L:B ring) G` ASSUME_TAC THENL
     [UNDISCH_TAC `valuation_subring (qexp_function_field_c (L:B ring) G)
       (ring_carrier(qexp_function_field_c (L:B ring) G) INTER
         laurent_localized_at_ker (L,kk) (red:B->C) (laurent_integral_coeffs
           L v))` THEN
      SIMP_TAC[valuation_subring];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_unit (subring_generated (qexp_function_field_c (L:B ring) G)
       (ring_carrier(qexp_function_field_c (L:B ring) G) INTER
         laurent_localized_at_ker (L,kk) (red:B->C) (laurent_integral_coeffs
           L v))) (ring_inv (laurent_field(L:B ring)) g)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[ring_unit; CARRIER_SUBRING_GENERATED_SUBRING;
                   CONJUNCT2 SUBRING_GENERATED; IN_INTER] THEN
      EXISTS_TAC `g:((1->num)->B)#((1->num)->B)->bool` THEN CONJ_TAC THENL
       [ASM_REWRITE_TAC[];
        REWRITE_TAC[QEXP_FUNCTION_FIELD_C; CONJUNCT2 SUBFIELD_GENERATED] THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    UNDISCH_TAC
     `laurent_red_loc (L,kk) (red:B->C) (laurent_integral_coeffs L v)
       (ring_inv (laurent_field(L:B ring)) g) = ring_0(laurent_field(kk:C
         ring)) <=>
      ~ring_unit (subring_generated (qexp_function_field_c (L:B ring) G)
        (ring_carrier(qexp_function_field_c (L:B ring) G) INTER
          laurent_localized_at_ker (L,kk) (red:B->C) (laurent_integral_coeffs
            L v))) (ring_inv (laurent_field(L:B ring)) g)` THEN
    ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Lifting independence through a reduction: if rho is a ring                *)
(* homomorphism from a valuation subring w of a field f to a ring l with     *)
(* nonzero 1 that maps the h-images of a field k lying in w into the         *)
(* h'-images of a field k', and t is a finite set independent over k'        *)
(* with lifts b y in w and rho(b y) = y, then the lifts are independent      *)
(* over k.                                                                   *)
(* ------------------------------------------------------------------------- *)

let RING_INDEPENDENT_VALUATION_SUBRING_HOMOMORPHISM_LIFT = prove
 (`!(k:A ring) (f:B ring) (h:A->B) w (k':C ring) (l:D ring) (h':C->D)
    (rho:B->D) (b:D->B) t.
     field k /\ ring_homomorphism(k,f) h /\ valuation_subring f w /\
     field k' /\ ring_homomorphism(k',l) h' /\ ~(ring_1 l = ring_0 l) /\
     ring_homomorphism(subring_generated f w,l) rho /\
     (!c. c IN ring_carrier k /\ h c IN w
          ==> ?c'. c' IN ring_carrier k' /\ h' c' = rho(h c)) /\
     FINITE t /\ ring_independent(k',l) h' t /\
     (!y. y IN t ==> b y IN w /\ rho(b y) = y)
     ==> ring_independent(k,f) h (IMAGE b t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(f:B ring) /\ (w:B->bool) subring_of f` STRIP_ASSUME_TAC
  THENL [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_0 f IN (w:B->bool) /\
    (!x y. x IN w /\ y IN w ==> ring_mul f x y IN w)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(w:B->bool) subring_of f` THEN SIMP_TAC[subring_of];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y:D. y IN t ==> (b:D->B) y IN ring_carrier f`
    ASSUME_TAC THENL [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `!x y:D. x IN t /\ y IN t /\ (b:D->B) x = b y ==> x = y`
    ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier k
        ==> (h:A->B) x IN ring_carrier f /\ (h x = ring_0 f <=> x = ring_0 k)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_monomorphism(k:A ring,f:B ring) h` MP_TAC THENL
     [MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
      ASM_SMT_TAC[field; TRIVIAL_RING_10];
      REWRITE_TAC[ring_monomorphism] THEN STRIP_TAC] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `f:B ring`; `h:A->B`] RING_HOMOMORPHISM_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN CONJ_TAC THENL
     [UNDISCH_TAC `ring_homomorphism(k:A ring,f:B ring) h` THEN
      REWRITE_TAC[ring_homomorphism] THEN ASM SET_TAC[];
      EQ_TAC THENL
       [ASM_SMT_TAC[RING_0]; DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `f:B ring`; `h:A->B`] RING_HOMOMORPHISM_MUL) THEN
  MP_TAC(ISPECL [`k:A ring`; `f:B ring`; `h:A->B`] RING_HOMOMORPHISM_INV) THEN
  MP_TAC(ISPECL [`k:A ring`; `f:B ring`; `h:A->B`] RING_HOMOMORPHISM_1) THEN
  MP_TAC(ISPECL [`k':C ring`; `l:D ring`; `h':C->D`] RING_HOMOMORPHISM_0) THEN
  MP_TAC(ISPECL [`k:A ring`; `f:B ring`; `h:A->B`] RING_HOMOMORPHISM_0) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`subring_generated f (w:B->bool)`; `l:D ring`; `rho:B->D`]
    RING_HOMOMORPHISM_MUL) THEN
  MP_TAC(ISPECL [`subring_generated f (w:B->bool)`; `l:D ring`; `rho:B->D`]
    RING_HOMOMORPHISM_0) THEN
  MP_TAC(ISPECL [`subring_generated f (w:B->bool)`; `l:D ring`; `rho:B->D`]
    RING_HOMOMORPHISM_1) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; CONJUNCT2 SUBRING_GENERATED]
  THEN REPEAT DISCH_TAC THEN
  ASM_SIMP_TAC[RING_INDEPENDENT_FINITE; FINITE_IMAGE] THEN
  CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `c:B->A` THEN
  MP_TAC(ISPECL [`f:B ring`; `b:D->B`;
                 `\x:B. ring_mul f ((h:A->B)(c x)) x`; `t:D->bool`]
    RING_SUM_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[FORALL_IN_IMAGE; o_DEF; BETA_THM] THEN STRIP_TAC THEN
  REWRITE_TAC[TAUT `p ==> q <=> ~(p /\ ~q)`; GSYM NOT_EXISTS_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `y0:D` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`f:B ring`; `w:B->bool`;
     `IMAGE (\y:D. (h:A->B)(c((b:D->B) y)))
            {y | y IN t /\ ~(c(b y) = ring_0 k)}`]
     VALUATION_SUBRING_FINITE_MINIMUM) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE; FINITE_RESTRICT; IMAGE_EQ_EMPTY;
                 FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[EXISTS_IN_IMAGE; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `y1:D` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(c:B->A)((b:D->B) y1) IN ring_carrier k /\
    (h:A->B)(c(b y1)) IN ring_carrier f /\ ~(h(c(b y1)) = ring_0 f) /\
    ring_inv f (h(c(b y1))) IN ring_carrier f /\
    h(ring_inv k (c(b y1))) = ring_inv f (h(c(b y1)))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_INV; FIELD_UNIT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:D. y IN t
          ==> ring_mul k ((c:B->A)((b:D->B) y)) (ring_inv k (c(b y1))) IN
              ring_carrier k /\
              (h:A->B)(ring_mul k (c(b y)) (ring_inv k (c(b y1)))) IN w`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:D` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RING_MUL; RING_INV] THEN
    ASM_CASES_TAC `(c:B->A)((b:D->B) y) = ring_0 k` THENL
     [ASM_SIMP_TAC[RING_MUL_LZERO; RING_INV; FIELD_UNIT];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y:D`) THEN
    ASM_SIMP_TAC[ring_div; RING_INV; FIELD_UNIT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?c2:D->C. !y. y IN t
                  ==> c2 y IN ring_carrier k' /\
                      (h':C->D)(c2 y) =
                      (rho:B->D)((h:A->B)(ring_mul k ((c:B->A)((b:D->B) y))
                                    (ring_inv k (c(b y1)))))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `y:D` THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(h':C->D)((c2:D->C) y1) = ring_1 l` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_MUL_RINV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:D. y IN t
          ==> ring_mul f ((h:A->B)(ring_mul k ((c:B->A)((b:D->B) y))
                                    (ring_inv k (c(b y1))))) (b y) IN w`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum f t (\y:D. ring_mul f ((h:A->B)(ring_mul k ((c:B->A)((b:D->B) y))
                                    (ring_inv k (c(b y1))))) (b y)) =
    ring_0 f`
  ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS
     `ring_mul f ((h:A->B)(ring_inv k ((c:B->A)((b:D->B) y1))))
        (ring_sum f t (\y:D. ring_mul f (h(c(b y))) (b y)))` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`f:B ring`;
                     `\y:D. ring_mul f ((h:A->B)((c:B->A)((b:D->B) y))) (b y)`;
                     `(h:A->B)(ring_inv k ((c:B->A)((b:D->B) y1)))`;
                     `t:D->bool`] RING_SUM_LMUL) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL; RING_INV]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y:D` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RING_INV; BETA_THM] THEN
      ASM_SIMP_TAC[RING_MUL_AC; RING_INV];
      ASM_SIMP_TAC[RING_MUL_RZERO; RING_INV]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y:D. y IN t ==> (c2:D->C) y = ring_0 k'` MP_TAC THENL
   [UNDISCH_TAC `ring_independent(k',l) (h':C->D) t` THEN
    ASM_SIMP_TAC[RING_INDEPENDENT_FINITE] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_SIMP_TAC[] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum l t ((rho:B->D) o
        (\y:D. ring_mul f ((h:A->B)(ring_mul k ((c:B->A)((b:D->B) y))
                                    (ring_inv k (c(b y1))))) (b y)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y:D` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[o_DEF];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `(rho:B->D)(ring_sum (subring_generated f w) t
        (\y:D. ring_mul f ((h:A->B)(ring_mul k ((c:B->A)((b:D->B) y))
                                    (ring_inv k (c(b y1))))) (b y)))` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN
      MP_TAC(ISPECL
       [`\y:D. ring_mul f ((h:A->B)(ring_mul k ((c:B->A)((b:D->B) y))
                                    (ring_inv k (c(b y1))))) (b y)`;
        `t:D->bool`]
       (MATCH_MP RING_HOMOMORPHISM_SUM (ASSUME
        `ring_homomorphism(subring_generated f (w:B->bool),l:D ring) rho`)))
      THEN
      ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
      ALL_TAC] THEN
    SIMP_TAC[RING_SUM_SUBRING_GENERATED; ASSUME `(w:B->bool) subring_of f`] THEN
    SUBGOAL_THEN
     `{y:D | y IN t /\
             ring_mul f ((h:A->B)(ring_mul k ((c:B->A)((b:D->B) y))
                                     (ring_inv k (c(b y1))))) (b y) IN w} = t`
    SUBST1_TAC THENL [ASM SET_TAC[]; ASM_REWRITE_TAC[]];
    DISCH_THEN(MP_TAC o SPEC `y1:D`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN UNDISCH_TAC `(h':C->D)((c2:D->C) y1) = ring_1 l` THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A set of elements of the q-expansion function field of G over kk that     *)
(* is independent over kk(j) has at most [FF : L(j)] elements, when FF       *)
(* is a finite extension of L(j) (with the setting of F2).                   *)
(* ------------------------------------------------------------------------- *)

let RING_INDEPENDENT_CARD_LE_GAUSS_QEXP_FUNCTION_FIELD_C = prove
 (`!(L:B ring) (h:real->B) v (kk:C ring) (red:B->C) G s.
     ring_homomorphism(rational_field,L) h /\
     valuation_subring L v /\ field kk /\
     ring_homomorphism(subring_generated L v,kk) red /\
     (!a. a IN v ==> (red a = ring_0 kk <=> ~ring_unit (subring_generated L
       v) a)) /\
     (!c. c IN ring_carrier kk ==> ?a. a IN v /\ red a = c) /\
     G SUBSET group_carrier modular_group /\
     finite_extension (subfield_generated (laurent_base_change
       (rational_field,L:B ring) (h:real->B)
        (qexp_function_field_c rational_field G)) (modular_jq L INSERT IMAGE
          (laurent_const L) (ring_carrier (L:B ring))),laurent_base_change
            (rational_field,L:B ring) (h:real->B)
        (qexp_function_field_c rational_field G)) I /\
     ring_independent (subfield_generated (qexp_function_field_c (kk:C ring)
       G) (modular_jq kk INSERT IMAGE (laurent_const kk)
        (ring_carrier (kk:C ring))),qexp_function_field_c (kk:C ring) G) I s
     ==> FINITE s /\ CARD s <= extension_degree (subfield_generated
       (laurent_base_change (rational_field,L:B ring) (h:real->B)
        (qexp_function_field_c rational_field G)) (modular_jq L INSERT IMAGE
          (laurent_const L) (ring_carrier (L:B ring))),laurent_base_change
            (rational_field,L:B ring) (h:real->B)
        (qexp_function_field_c rational_field G)) I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(L:B ring) /\ (v:B->bool) subring_of L` STRIP_ASSUME_TAC
  THENL [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN
   `field(laurent_field(L:B ring)) /\ field(laurent_field(kk:C ring))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[LAURENT_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `field(laurent_base_change (rational_field,L:B ring) (h:real->B)
        (qexp_function_field_c rational_field G)) /\
          field(qexp_function_field_c (kk:C ring) G) /\
            field(subfield_generated (laurent_base_change (rational_field,L:B
              ring) (h:real->B)
        (qexp_function_field_c rational_field G)) (modular_jq L INSERT IMAGE
          (laurent_const L) (ring_carrier (L:B ring)))) /\
            field(subfield_generated (qexp_function_field_c (kk:C ring) G)
              (modular_jq kk INSERT IMAGE (laurent_const kk)
        (ring_carrier (kk:C ring))))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C;
                 QEXP_FUNCTION_FIELD_C; FIELD_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `(s:(((1->num)->C)#((1->num)->C)->bool)->bool) SUBSET
    ring_carrier(qexp_function_field_c (kk:C ring) G)` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_INDEPENDENT_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?b:(((1->num)->C)#((1->num)->C)->bool)->(((1->num)->B)#((1->num)->B)->bool).
      !y. y IN ring_carrier(qexp_function_field_c (kk:C ring) G)
          ==> b y IN ring_carrier(laurent_base_change (rational_field,L:B
            ring) (h:real->B)
        (qexp_function_field_c rational_field G)) INTER
          laurent_localized_at_ker (L,kk) (red:B->C)
        (laurent_integral_coeffs L v) /\
              laurent_red_loc (L,kk) (red:B->C) (laurent_integral_coeffs L v)
                (b y) = y`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC EXISTS_GAUSS_QEXP_FUNCTION_FIELD_C_RED_LOC_EQ THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`L:B ring`; `h:real->B`; `v:B->bool`; `kk:C ring`;
                 `red:B->C`; `G:mat2->bool`]
    VALUATION_SUBRING_GAUSS_QEXP_FUNCTION_FIELD_C) THEN
  MP_TAC(ISPECL [`L:B ring`; `h:real->B`; `v:B->bool`; `kk:C ring`;
                 `red:B->C`; `G:mat2->bool`]
    RING_HOMOMORPHISM_GAUSS_QEXP_FUNCTION_FIELD_C_RED_LOC) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(subfield_generated (qexp_function_field_c
    (kk:C ring) G) (modular_jq kk INSERT IMAGE (laurent_const kk)
        (ring_carrier (kk:C ring))),laurent_field(kk:C ring)) I`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBFIELD_GENERATED THEN
    REWRITE_TAC[QEXP_FUNCTION_FIELD_C; RING_HOMOMORPHISM_SUBFIELD_INCLUSION];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_1(laurent_field(kk:C ring)) =
                  ring_0(laurent_field kk))` ASSUME_TAC THENL
   [UNDISCH_TAC `field(laurent_field(kk:C ring))` THEN SIMP_TAC[field];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier(subfield_generated (laurent_base_change
     (rational_field,L:B ring) (h:real->B)
        (qexp_function_field_c rational_field G)) (modular_jq L INSERT IMAGE
          (laurent_const L) (ring_carrier (L:B ring)))) /\ c IN
            ring_carrier(laurent_base_change (rational_field,L:B ring)
              (h:real->B)
        (qexp_function_field_c rational_field G)) INTER
          laurent_localized_at_ker (L,kk) (red:B->C)
        (laurent_integral_coeffs L v)
        ==> ?c'. c' IN ring_carrier(subfield_generated (qexp_function_field_c
          (kk:C ring) G) (modular_jq kk INSERT IMAGE (laurent_const kk)
        (ring_carrier (kk:C ring)))) /\ c' = laurent_red_loc (L,kk) (red:B->
          C) (laurent_integral_coeffs L v) c`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_INTER] THEN REPEAT STRIP_TAC THEN
    EXISTS_TAC `laurent_red_loc (L,kk) (red:B->C) (laurent_integral_coeffs L
      v) c` THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`L:B ring`; `h:real->B`; `v:B->bool`; `kk:C ring`;
                   `red:B->C`; `G:mat2->bool`; `c:(((1->num)->B)#((1->num)->
                     B)->bool)`]
      RED_LOC_ADJOIN_MODULAR_JQ_GAUSS_QEXP_FUNCTION_FIELD_C) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. FINITE t /\ t SUBSET (s:(((1->num)->C)#((1->num)->C)->bool)->bool)
        ==> CARD t <= extension_degree (subfield_generated
          (laurent_base_change (rational_field,L:B ring) (h:real->B)
        (qexp_function_field_c rational_field G)) (modular_jq L INSERT IMAGE
          (laurent_const L) (ring_carrier (L:B ring))),laurent_base_change
            (rational_field,L:B ring) (h:real->B)
        (qexp_function_field_c rational_field G)) I`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:(((1->num)->C)#((1->num)->C)->bool)->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(t:(((1->num)->C)#((1->num)->C)->bool)->bool) SUBSET
      ring_carrier(qexp_function_field_c (kk:C ring) G)` ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBSET_TRANS]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_independent (subfield_generated (qexp_function_field_c (kk:C ring)
       G) (modular_jq kk INSERT IMAGE (laurent_const kk)
        (ring_carrier (kk:C ring))),laurent_field(kk:C ring)) I (t:(((1->num)->
          C)#((1->num)->C)->bool)->bool)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`I:(((1->num)->C)#((1->num)->C)->bool)->(((1->num)->C)#
       ((1->num)->C)->bool)`; `I:(((1->num)->C)#((1->num)->C)->bool)->(((1->
         num)->C)#((1->num)->C)->bool)`; `subfield_generated
           (qexp_function_field_c (kk:C ring) G) (modular_jq kk INSERT IMAGE
             (laurent_const kk)
        (ring_carrier (kk:C ring)))`; `qexp_function_field_c (kk:C ring) G`;
                     `laurent_field(kk:C ring)`; `t:(((1->num)->C)#((1->num)->
                       C)->bool)->bool`]
        RING_INDEPENDENT_MONOMORPHIC_IMAGE) THEN
      REWRITE_TAC[I_O_ID; IMAGE_I; RING_HOMOMORPHISM_SUBFIELD_INCLUSION] THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
        ONCE_REWRITE_TAC[GSYM SUBRING_GENERATED_BY_SUBFIELD_GENERATED] THEN
        REWRITE_TAC[I_DEF; RING_MONOMORPHISM_INCLUSION];
        DISCH_THEN SUBST1_TAC THEN ASM_SMT_TAC[RING_INDEPENDENT_MONO]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!y. y IN t
          ==> (b:(((1->num)->C)#((1->num)->C)->bool)->(((1->num)->B)#((1->
            num)->B)->bool)) y IN ring_carrier(laurent_base_change
              (rational_field,L:B ring) (h:real->B)
        (qexp_function_field_c rational_field G)) INTER
          laurent_localized_at_ker (L,kk) (red:B->C)
        (laurent_integral_coeffs L v) /\
              laurent_red_loc (L,kk) (red:B->C) (laurent_integral_coeffs L v)
                (b y) = y`
    ASSUME_TAC THENL
     [X_GEN_TAC `y:(((1->num)->C)#((1->num)->C)->bool)` THEN DISCH_TAC THEN
       FIRST_ASSUM MATCH_MP_TAC THEN
      UNDISCH_TAC `(t:(((1->num)->C)#((1->num)->C)->bool)->bool) SUBSET
        ring_carrier(qexp_function_field_c (kk:C ring) G)` THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_independent (subfield_generated (laurent_base_change
      (rational_field,L:B ring) (h:real->B)
        (qexp_function_field_c rational_field G)) (modular_jq L INSERT IMAGE
          (laurent_const L) (ring_carrier (L:B ring))),laurent_base_change
            (rational_field,L:B ring) (h:real->B)
        (qexp_function_field_c rational_field G)) I (IMAGE (b:(((1->num)->C)#
          ((1->num)->C)->bool)->(((1->num)->B)#((1->num)->B)->bool)) t)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC(ISPECL
       [`subfield_generated (laurent_base_change (rational_field,L:B ring)
         (h:real->B)
        (qexp_function_field_c rational_field G)) (modular_jq L INSERT IMAGE
          (laurent_const L) (ring_carrier (L:B ring)))`; `laurent_base_change
            (rational_field,L:B ring) (h:real->B)
        (qexp_function_field_c rational_field G)`; `I:(((1->num)->B)#((1->
          num)->B)->bool)->(((1->num)->B)#((1->num)->B)->bool)`;
            `ring_carrier(laurent_base_change (rational_field,L:B ring)
              (h:real->B)
        (qexp_function_field_c rational_field G)) INTER
          laurent_localized_at_ker (L,kk) (red:B->C)
        (laurent_integral_coeffs L v)`;
        `subfield_generated (qexp_function_field_c (kk:C ring) G) (modular_jq
          kk INSERT IMAGE (laurent_const kk)
        (ring_carrier (kk:C ring)))`; `laurent_field(kk:C ring)`; `I:(((1->
          num)->C)#((1->num)->C)->bool)->(((1->num)->C)#((1->num)->C)->
            bool)`; `laurent_red_loc (L,kk) (red:B->C)
              (laurent_integral_coeffs L v)`;
        `b:(((1->num)->C)#((1->num)->C)->bool)->(((1->num)->B)#((1->num)->B)->
          bool)`; `t:(((1->num)->C)#((1->num)->C)->bool)->bool`]
       RING_INDEPENDENT_VALUATION_SUBRING_HOMOMORPHISM_LIFT) THEN
      ASM_REWRITE_TAC[RING_HOMOMORPHISM_SUBFIELD_INCLUSION; I_THM];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`I:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->B)#((1->
      num)->B)->bool)`; `subfield_generated (laurent_base_change
        (rational_field,L:B ring) (h:real->B)
        (qexp_function_field_c rational_field G)) (modular_jq L INSERT IMAGE
          (laurent_const L) (ring_carrier (L:B ring)))`; `laurent_base_change
            (rational_field,L:B ring) (h:real->B)
        (qexp_function_field_c rational_field G)`;
                   `IMAGE (b:(((1->num)->C)#((1->num)->C)->bool)->(((1->num)->
                     B)#((1->num)->B)->bool)) t`]
      RING_INDEPENDENT_CARD_LE_EXTENSION_DEGREE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `CARD(IMAGE (b:(((1->num)->C)#((1->num)->C)->bool)->(((1->
      num)->B)#((1->num)->B)->bool)) t) = CARD t` ASSUME_TAC THENL
     [MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[] THEN
      MAP_EVERY X_GEN_TAC [`x:(((1->num)->C)#((1->num)->C)->bool)`; `y:(((1->
        num)->C)#((1->num)->C)->bool)`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))
      THEN DISCH_THEN(MP_TAC o AP_TERM `laurent_red_loc (L,kk) (red:B->C)
        (laurent_integral_coeffs L v)`) THEN ASM_SIMP_TAC[];
      ASM_ARITH_TAC];
    ALL_TAC] THEN
  ASM_CASES_TAC `FINITE(s:(((1->num)->C)#((1->num)->C)->bool)->bool)` THENL
   [ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[SUBSET_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`extension_degree (subfield_generated (laurent_base_change
    (rational_field,L:B ring) (h:real->B)
        (qexp_function_field_c rational_field G)) (modular_jq L INSERT IMAGE
          (laurent_const L) (ring_carrier (L:B ring))),laurent_base_change
            (rational_field,L:B ring) (h:real->B)
        (qexp_function_field_c rational_field G)) I + 1`; `s:(((1->num)->C)#
          ((1->num)->C)->bool)->bool`]
    CHOOSE_SUBSET_STRONG) THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:(((1->num)->C)#((1->num)->C)->bool)->bool`
    STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `u:(((1->num)->C)#((1->num)->C)->bool)->bool`)
    THEN ASM_REWRITE_TAC[] THEN
  ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Hence the q-expansion function field of G over kk is a finite             *)
(* extension of kk(j) of degree at most [FF : L(j)].                         *)
(* ------------------------------------------------------------------------- *)

let FINITE_EXTENSION_DEGREE_LE_GAUSS_QEXP_FUNCTION_FIELD_C = prove
 (`!(L:B ring) (h:real->B) v (kk:C ring) (red:B->C) G.
     ring_homomorphism(rational_field,L) h /\
     valuation_subring L v /\ field kk /\
     ring_homomorphism(subring_generated L v,kk) red /\
     (!a. a IN v ==> (red a = ring_0 kk <=> ~ring_unit (subring_generated L
       v) a)) /\
     (!c. c IN ring_carrier kk ==> ?a. a IN v /\ red a = c) /\
     G SUBSET group_carrier modular_group /\
     finite_extension (subfield_generated (laurent_base_change
       (rational_field,L:B ring) (h:real->B)
        (qexp_function_field_c rational_field G)) (modular_jq L INSERT IMAGE
          (laurent_const L) (ring_carrier (L:B ring))),laurent_base_change
            (rational_field,L:B ring) (h:real->B)
        (qexp_function_field_c rational_field G)) I
     ==> finite_extension (subfield_generated (qexp_function_field_c (kk:C
       ring) G) (modular_jq kk INSERT IMAGE (laurent_const kk)
        (ring_carrier (kk:C ring))),qexp_function_field_c (kk:C ring) G) I /\
         extension_degree (subfield_generated (qexp_function_field_c (kk:C
           ring) G) (modular_jq kk INSERT IMAGE (laurent_const kk)
        (ring_carrier (kk:C ring))),qexp_function_field_c (kk:C ring) G) I <=
          extension_degree (subfield_generated (laurent_base_change
            (rational_field,L:B ring) (h:real->B)
        (qexp_function_field_c rational_field G)) (modular_jq L INSERT IMAGE
          (laurent_const L) (ring_carrier (L:B ring))),laurent_base_change
            (rational_field,L:B ring) (h:real->B)
        (qexp_function_field_c rational_field G)) I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!s. ring_independent (subfield_generated (qexp_function_field_c (kk:C
     ring) G) (modular_jq kk INSERT IMAGE (laurent_const kk)
        (ring_carrier (kk:C ring))),qexp_function_field_c (kk:C ring) G) I s
        ==> FINITE s /\ CARD s <= extension_degree (subfield_generated
          (laurent_base_change (rational_field,L:B ring) (h:real->B)
        (qexp_function_field_c rational_field G)) (modular_jq L INSERT IMAGE
          (laurent_const L) (ring_carrier (L:B ring))),laurent_base_change
            (rational_field,L:B ring) (h:real->B)
        (qexp_function_field_c rational_field G)) I`
  ASSUME_TAC THENL
   [X_GEN_TAC `s:(((1->num)->C)#((1->num)->C)->bool)->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`L:B ring`; `h:real->B`; `v:B->bool`; `kk:C ring`;
                   `red:B->C`; `G:mat2->bool`; `s:(((1->num)->C)#((1->num)->
                     C)->bool)->bool`]
      RING_INDEPENDENT_CARD_LE_GAUSS_QEXP_FUNCTION_FIELD_C) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `field(subfield_generated (qexp_function_field_c (kk:C ring)
    G) (modular_jq kk INSERT IMAGE (laurent_const kk)
        (ring_carrier (kk:C ring)))) /\ field(qexp_function_field_c (kk:C
          ring) G)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[QEXP_FUNCTION_FIELD_C; FIELD_SUBFIELD_GENERATED;
                 LAURENT_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_monomorphism(subfield_generated (qexp_function_field_c
    (kk:C ring) G) (modular_jq kk INSERT IMAGE (laurent_const kk)
        (ring_carrier (kk:C ring))),qexp_function_field_c (kk:C ring) G) I /\
                ring_homomorphism(subfield_generated (qexp_function_field_c
                  (kk:C ring) G) (modular_jq kk INSERT IMAGE (laurent_const kk)
        (ring_carrier (kk:C ring))),qexp_function_field_c (kk:C ring) G) I`
          STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[RING_HOMOMORPHISM_SUBFIELD_INCLUSION] THEN
    ONCE_REWRITE_TAC[GSYM SUBRING_GENERATED_BY_SUBFIELD_GENERATED] THEN
    REWRITE_TAC[I_DEF; RING_MONOMORPHISM_INCLUSION];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`I:(((1->num)->C)#((1->num)->C)->bool)->(((1->num)->C)#((1->
     num)->C)->bool)`; `subfield_generated (qexp_function_field_c (kk:C ring)
       G) (modular_jq kk INSERT IMAGE (laurent_const kk)
        (ring_carrier (kk:C ring)))`; `qexp_function_field_c (kk:C ring) G`]
          RING_BASIS_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `b:(((1->num)->C)#((1->
      num)->C)->bool)->bool`) THEN
    MP_TAC(ISPECL [`I:(((1->num)->C)#((1->num)->C)->bool)->(((1->num)->C)#((1->
      num)->C)->bool)`; `subfield_generated (qexp_function_field_c (kk:C
        ring) G) (modular_jq kk INSERT IMAGE (laurent_const kk)
        (ring_carrier (kk:C ring)))`; `qexp_function_field_c (kk:C ring) G`;
          `b:(((1->num)->C)#((1->num)->C)->bool)->bool`]
      FINITE_EXTENSION_ANY) THEN
    ASM_REWRITE_TAC[field_extension] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SMT_TAC[ring_basis];
    MATCH_MP_TAC EXTENSION_DEGREE_LE_INDEPENDENT_BOUND THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* For a field L with an algebra map from Q, a valuation subring v of L      *)
(* with maximal ideal m and residue field kk, and G of finite index in       *)
(* SL2(Z) containing T, the q-expansion of j over kk lies in the             *)
(* q-expansion function field of G over kk, is transcendental over kk        *)
(* there, that field is finite over kk(j), and its degree is at most the     *)
(* degree of the base change FF over L(j).                                   *)
(* ------------------------------------------------------------------------- *)

let EXISTS_TRANSCENDENTAL_FINITE_DIM_QEXP_FUNCTION_FIELD_C_RESIDUE_FIELD =
 prove
 (`!(L:B ring) (h:real->B) v m G.
     field L /\ ring_homomorphism(rational_field,L) h /\
     valuation_subring L v /\ maximal_ideal (subring_generated L v) m /\
     G subgroup_of modular_group /\
     (?s. FINITE s /\ s SUBSET group_carrier modular_group /\
          !g. g IN group_carrier modular_group
              ==> ?x. x IN s /\
                  ring_matrix_mul integer_ring g (mat2_adj x) IN G) /\
     sl2_t IN G
     ==> ?x. x IN ring_carrier(qexp_function_field_c (quotient_ring
       (subring_generated (L:B ring) v) m) G) /\
             x = modular_jq (quotient_ring (subring_generated (L:B ring) v)
               m) /\
             transcendental_over (quotient_ring (subring_generated (L:B ring)
               v) m,qexp_function_field_c (quotient_ring (subring_generated
                 (L:B ring) v) m) G)
               (laurent_const (quotient_ring (subring_generated (L:B ring) v)
                 m)) x /\
             finite_extension
              (subfield_generated (qexp_function_field_c (quotient_ring
                (subring_generated (L:B ring) v) m) G)
                (x INSERT IMAGE (laurent_const (quotient_ring
                  (subring_generated (L:B ring) v) m))
                                (ring_carrier (quotient_ring
                                  (subring_generated (L:B ring) v) m))),
               qexp_function_field_c (quotient_ring (subring_generated (L:B
                 ring) v) m) G) I /\
             !y. y IN ring_carrier(laurent_base_change (rational_field,L:B
               ring) (h:real->B)
        (qexp_function_field_c rational_field G)) /\ y = modular_jq L
                 ==> extension_degree
                      (subfield_generated (qexp_function_field_c
                        (quotient_ring (subring_generated (L:B ring) v) m) G)
                        (x INSERT IMAGE (laurent_const (quotient_ring
                          (subring_generated (L:B ring) v) m))
                                        (ring_carrier (quotient_ring
                                          (subring_generated (L:B ring) v)
                                              m))),
                       qexp_function_field_c (quotient_ring
                         (subring_generated (L:B ring) v) m) G) I <=
                     extension_degree
                      (subfield_generated (laurent_base_change
                        (rational_field,L:B ring) (h:real->B)
        (qexp_function_field_c rational_field G))
                        (y INSERT IMAGE (laurent_const L) (ring_carrier L)),
                       laurent_base_change (rational_field,L:B ring)
                           (h:real->B)
        (qexp_function_field_c rational_field G)) I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `G SUBSET group_carrier modular_group` ASSUME_TAC THENL
   [UNDISCH_TAC `G subgroup_of modular_group` THEN
    SIMP_TAC[subgroup_of; SL2Z_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v:B->bool) subring_of L` ASSUME_TAC THENL
   [ASM_MESON_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_ideal (subring_generated (L:B ring) v) m` ASSUME_TAC
  THENL
   [UNDISCH_TAC `maximal_ideal (subring_generated (L:B ring) v) m` THEN
    SIMP_TAC[maximal_ideal; proper_ideal];
    ALL_TAC] THEN
  SUBGOAL_THEN `field(quotient_ring (subring_generated (L:B ring) v) m)`
    ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_QUOTIENT_RING]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(subring_generated (L:B ring) v,quotient_ring
     (subring_generated (L:B ring) v) m)
      (ring_coset (subring_generated L v) m)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN v
        ==> (ring_coset (subring_generated (L:B ring) v) m a =
             ring_0(quotient_ring (subring_generated (L:B ring) v) m) <=>
             ~ring_unit (subring_generated L v) a)`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:B` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[QUOTIENT_RING_0; RING_COSET_EQ_IDEAL;
                 CARRIER_SUBRING_GENERATED_SUBRING] THEN
    MP_TAC(ISPECL [`subring_generated (L:B ring) v`; `m:B->bool`]
      LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
    ASM_SIMP_TAC[VALUATION_SUBRING_IMP_LOCAL] THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[IN_ELIM_THM; CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier(quotient_ring (subring_generated (L:B ring) v) m)
        ==> ?a. a IN v /\ ring_coset (subring_generated (L:B ring) v) m a = c`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; CARRIER_SUBRING_GENERATED_SUBRING] THEN
    SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`L:B ring`; `h:real->B`; `G:mat2->bool`]
    FINITE_EXTENSION_ADJOIN_MODULAR_JQ_LAURENT_BASE_CHANGE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [EXISTS_TAC `s:mat2->bool` THEN ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`L:B ring`; `h:real->B`; `v:B->bool`; `quotient_ring
    (subring_generated (L:B ring) v) m`;
                 `ring_coset (subring_generated (L:B ring) v) m`;
                 `G:mat2->bool`]
    FINITE_EXTENSION_DEGREE_LE_GAUSS_QEXP_FUNCTION_FIELD_C) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EXISTS_TAC `modular_jq(quotient_ring (subring_generated (L:B ring) v) m)` THEN
  MP_TAC(ISPECL [`quotient_ring (subring_generated (L:B ring) v) m`; `G:mat2->
    bool`]
    QEXP_FUNCTION_FIELD_C_MODULAR_JQ_TRANSCENDENTAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[transcendental_over]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]);;

prioritize_real();;

the_interface := qexpresfield_fin_saved_interface;;
