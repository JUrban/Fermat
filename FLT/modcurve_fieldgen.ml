(* ========================================================================= *)
(* Generation of the function fields of X_0(n) and base change of the        *)
(* q-expansion function fields.                                              *)
(*                                                                           *)
(* Over a field k, the function field x0_function_field k n (constants, j    *)
(* and j(q^n)) of X_0(n), n <> 0, contains every j(q^d) with d dividing n if *)
(* and only if it equals the full function field x0_function_field_full k n  *)
(* (constants and all such                                                   *)
(* j(q^d)) (X0_FUNCTION_FIELD_GENERATION_IFF_FULL_EQ), so the two fields     *)
(* agree at every prime                                                      *)
(* level (X0_FUNCTION_FIELD_FULL_EQ_PRIME). For any ring homomorphism h      *)
(* between fields k and l, the q-expansion function field                    *)
(* qexp_function_field_c l G is the base change along h of                   *)
(* qexp_function_field_c k G (QEXP_FUNCTION_FIELD_C_LAURENT_BASE_CHANGE; the *)
(* case k = rational_field is LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C of   *)
(* FLT/modcurve_x1.ml, whose proof is adapted here).                         *)
(*                                                                           *)
(* Main statements: X0_FUNCTION_FIELD_GENERATION_IFF_FULL_EQ,                *)
(* X0_FUNCTION_FIELD_FULL_EQ_PRIME, COEFFEMB_JQ_IN_LAURENT_BASE_CHANGE_X1    *)
(* and QEXP_FUNCTION_FIELD_C_LAURENT_BASE_CHANGE.                            *)
(* The coefficient image of j over a field l with a ring homomorphism from  *)
(* Q lies in the base change of the X_1(N) function field                    *)
(* (COEFFEMB_JQ_IN_LAURENT_BASE_CHANGE_X1).                                  *)
(* Helper: INT_SERIES_C_IN_LAURENT_FIELD (int_series_c k p lies in k((q));   *)
(* proved inline in LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C). No new       *)
(* constants. The file needs FLT/jonehecke.ml (for x1_function_field; it     *)
(* loads FLT/modcurve_x1.ml).                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Library/wo.ml";;
needs "Library/card.ml";;
needs "Library/permutations.ml";;
needs "Library/products.ml";;
needs "Library/floor.ml";;
needs "Library/frag.ml";;
needs "Library/prime.ml";;
needs "Library/grouptheory.ml";;
needs "Multivariate/misc.ml";;
needs "Library/iter.ml";;
needs "Multivariate/metric.ml";;
needs "Multivariate/homology.ml";;
needs "Library/matroids.ml";;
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
needs "Library/binomial.ml";;
needs "Library/pocklington.ml";;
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
needs "FLT/jonehecke.ml";;
type_invention_error := true;;

let modcurve_fieldgen_saved_interface = !the_interface;;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Generation of the function field of X_0(n).                               *)
(* ------------------------------------------------------------------------- *)

(* For n <> 0 the field x0_function_field k n contains every j(q^d) with     *)
(* d dividing n if and only if it equals x0_function_field_full k n.         *)
let X0_FUNCTION_FIELD_GENERATION_IFF_FULL_EQ = prove
 (`!(k:A ring) n.
        field k /\ ~(n = 0)
        ==> ((!d. d divides n /\ ~(d = 0)
                  ==> laurent_qexpand k d (modular_jq k) IN
                      ring_carrier(x0_function_field k n)) <=>
             x0_function_field_full k n = x0_function_field k n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `IMAGE (laurent_const k) (ring_carrier k) UNION
    {modular_jq k, laurent_qexpand k n (modular_jq k)} SUBSET
    ring_carrier(laurent_field (k:A ring))`
  ASSUME_TAC THENL
   [REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE; INSERT_SUBSET;
                EMPTY_SUBSET] THEN
    ASM_SIMP_TAC[LAURENT_CONST; MODULAR_JQ; LAURENT_QEXPAND];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `n:num` o MATCH_MP MC_X0_FULL_GENS) THEN
  EQ_TAC THENL
   [DISCH_TAC THEN REWRITE_TAC[x0_function_field_full; x0_function_field] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_SUBSET_EQ THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[LAURENT_FIELD];
      REWRITE_TAC[UNION_SUBSET] THEN CONJ_TAC THENL
       [TRANS_TAC SUBSET_TRANS
         `IMAGE (laurent_const k) (ring_carrier k) UNION
          {modular_jq k, laurent_qexpand k n (modular_jq (k:A ring))}` THEN
        REWRITE_TAC[SUBSET_UNION] THEN
        MATCH_MP_TAC SUBFIELD_GENERATED_SUBSET_CARRIER_SUBSET THEN
        ASM_REWRITE_TAC[];
        REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
        ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM(MP_TAC o SPEC `d:num`) THEN
        ASM_REWRITE_TAC[x0_function_field]];
      TRANS_TAC SUBSET_TRANS
       `IMAGE (laurent_const k) (ring_carrier k) UNION
        {x | ?d. ~(d = 0) /\ d divides n /\
                 x = laurent_qexpand k d (modular_jq (k:A ring))}` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[UNION_SUBSET; SUBSET_UNION] THEN
        REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET; IN_UNION; IN_ELIM_THM] THEN
        CONJ_TAC THEN DISJ2_TAC THENL
         [EXISTS_TAC `1` THEN
          ASM_SIMP_TAC[LAURENT_QEXPAND_1; MODULAR_JQ; DIVIDES_1; ARITH_EQ];
          EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[DIVIDES_REFL]];
        MATCH_MP_TAC SUBFIELD_GENERATED_SUBSET_CARRIER_SUBSET THEN
        ASM_REWRITE_TAC[]]];
    DISCH_TAC THEN X_GEN_TAC `d:num` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[x0_function_field_full] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN DISJ2_TAC THEN
    EXISTS_TAC `d:num` THEN ASM_REWRITE_TAC[]]);;

(* At a prime level p the two fields agree.                                  *)
let X0_FUNCTION_FIELD_FULL_EQ_PRIME = prove
 (`!(k:A ring) p.
        field k /\ prime p
        ==> x0_function_field_full k p = x0_function_field k p`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`]
    X0_FUNCTION_FIELD_GENERATION_IFF_FULL_EQ) THEN
  ASM_SIMP_TAC[PRIME_IMP_NZ; X0_FUNCTION_FIELD_GENERATION_PRIME]);;

(* ------------------------------------------------------------------------- *)
(* Base change of the q-expansion function fields.                           *)
(* ------------------------------------------------------------------------- *)

(* Helper: int_series_c k p lies in k((q)) (proved inline in                 *)
(* LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C of FLT/modcurve_x1.ml).         *)
let INT_SERIES_C_IN_LAURENT_FIELD = prove
 (`!(k:A ring) p.
        field k ==> int_series_c k p IN ring_carrier(laurent_field k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[INT_SERIES_C] THEN
  SUBGOAL_THEN
   `(\m:1->num. ring_of_int (k:A ring) ((p:(1->num)->int) m)) IN
    ring_carrier(powser_ring k (:1))`
  ASSUME_TAC THENL
   [REWRITE_TAC[POWSER_RING; IN_ELIM_THM; ring_powerseries; RING_OF_INT;
                SUBSET_UNIV; INFINITE] THEN
    MESON_TAC[HAS_SIZE_1; HAS_SIZE; FINITE_SUBSET; SUBSET_UNIV];
    ASM_SIMP_TAC[LRF_EMBED; LAURENT_FIELD]]);;

(* For any ring homomorphism h between fields k and l, qexp_function_field_c *)
(* l G is the base change along h of qexp_function_field_c k G.              *)
let QEXP_FUNCTION_FIELD_C_LAURENT_BASE_CHANGE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) G.
        field k /\ field l /\ ring_homomorphism(k,l) h
        ==> qexp_function_field_c l G =
            laurent_base_change (k,l) h (qexp_function_field_c k G)`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`;
    `IMAGE (laurent_const k) (ring_carrier k) UNION
     int_form_ratios_c (k:A ring) (G:mat2->bool)`]
    LAURENT_BASE_CHANGE_SUBFIELD_GENERATED) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[UNION_SUBSET] THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      MP_TAC(ISPEC `k:A ring` LAURENT_CONST) THEN ASM_SIMP_TAC[];
      REWRITE_TAC[SUBSET; INT_FORM_RATIOS_C; IN_ELIM_THM] THEN
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_DIV THEN CONJ_TAC THEN
      MATCH_MP_TAC INT_SERIES_C_IN_LAURENT_FIELD THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  AP_TERM_TAC THEN REWRITE_TAC[IMAGE_UNION] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `G:mat2->bool`]
    LAURENT_COEFFMAP_INT_FORM_RATIOS_C) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC(SET_RULE
   `(t:A->bool) SUBSET s ==> s UNION (t UNION u) = s UNION u`) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  X_GEN_TAC `c:A` THEN DISCH_TAC THEN
  REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `(h:A->B) c` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC LAURENT_COEFFMAP_CONST THEN ASM_REWRITE_TAC[];
    RULE_ASSUM_TAC(REWRITE_RULE
      [RING_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE]) THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* j in the base change of the X_1(N) function field.                        *)
(* ------------------------------------------------------------------------- *)

(* The coefficient image of j along a ring homomorphism g from Q to a        *)
(* field l lies in the base change of x1_function_field N along g.           *)
let COEFFEMB_JQ_IN_LAURENT_BASE_CHANGE_X1 = prove
 (`!(l:B ring) (g:real->B) N.
        field l /\ ring_homomorphism(rational_field,l) g /\ ~(N = 0)
        ==> laurent_coeffmap (rational_field,l) g (modular_jq rational_field)
            IN ring_carrier
                (laurent_base_change (rational_field,l) g
                   (x1_function_field N))`,
  REPEAT STRIP_TAC THEN ASSUME_TAC FIELD_RATIONAL_FIELD THEN
  SUBGOAL_THEN
   `modular_jq rational_field IN ring_carrier(x1_function_field N)`
  ASSUME_TAC THENL
   [REWRITE_TAC[x1_function_field; x1_function_field_c;
                QEXP_FUNCTION_FIELD_C] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
    ASM_SIMP_TAC[MODULAR_JQ; IN_UNION; MODULAR_JQ_IN_INT_FORM_RATIOS_C;
                 GAMMA1_SUBSET_SL2Z];
    ALL_TAC] THEN
  REWRITE_TAC[laurent_base_change] THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `l:B ring`; `g:real->B`;
                   `modular_jq rational_field`] LAURENT_COEFFMAP) THEN
    ASM_SIMP_TAC[MODULAR_JQ];
    REWRITE_TAC[IN_UNION] THEN DISJ2_TAC THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]]);;

the_interface := modcurve_fieldgen_saved_interface;;
