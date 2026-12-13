(* ========================================================================= *)
(* Modular function fields at level M p. Let k be a field,                   *)
(* L = k((q)) the Laurent series field, j = modular_jq k and j_N =           *)
(* laurent_qexpand k N j = j(q^N). For M nonzero, p prime and z in k of      *)
(* order M p, if the degree and full-level hypotheses hold at every          *)
(* divisor of M (as in MINPOLY_JQNMODC_MAP_EQ_PROD_SLOTS), then j_M lies     *)
(* in x0_function_field k (M p) = k(j, j_(M p)). Proof: the polynomial       *)
(* Phi_p(X, j_(M p)) over F = k(j, j_(M p)) and the minimal polynomial of    *)
(* j_M over k(j), both mapped by q -> q^(M p), have j(q^(M M p)) as their    *)
(* only common root (slot roots, coset product, LAURENT_QTWIST_JQ_QEXPAND_   *)
(* INJ), so it lies in the image of F (POLY_UNIQUE_COMMON_ROOT_IN_BASE).     *)
(* Second: the degree of the full-level field at M l over the image of       *)
(* the one at M under q -> q^l is l or l + 1 (l prime), from                 *)
(* X0_FUNCTION_FIELD_FULL_QEXPAND_RELFINRANK.                                *)
(*                                                                           *)
(* No new definitions, overloads or infixes; the numeral priority num is     *)
(* pinned and the interface restored.                                        *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 2 theorems of this file is kept.     *)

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
needs "100/perfect.ml";;
needs "100/sqrt.ml";;
needs "Multivariate/lpspaces.ml";;
needs "100/fourier.ml";;
needs "Elliptic/diophantine.ml";;
needs "Elliptic/nfdioph.ml";;
needs "Elliptic/nfheight.ml";;
needs "Elliptic/ecisog.ml";;
needs "Elliptic/mordell.ml";;
needs "Elliptic/nagell.ml";;
needs "Elliptic/flt4.ml";;
needs "Elliptic/ecreduce.ml";;
needs "Elliptic/congruent.ml";;
needs "Elliptic/eisenstein.ml";;
needs "Elliptic/flt3.ml";;
needs "Elliptic/euler.ml";;
needs "Elliptic/eds.ml";;
needs "Elliptic/mwheight.ml";;
needs "Elliptic/descent2.ml";;
needs "Elliptic/posdef.ml";;
needs "Elliptic/descent3.ml";;
needs "Elliptic/ecrank.ml";;
needs "Elliptic/ectorsion.ml";;
needs "Elliptic/mordellweil.ml";;
needs "Elliptic/nfmw.ml";;
needs "Elliptic/nfcanheight.ml";;
needs "Elliptic/edsval.ml";;
needs "Elliptic/frey.ml";;
needs "Elliptic/minimal.ml";;
needs "Elliptic/mordell3.ml";;
needs "Elliptic/sylvester.ml";;
needs "Elliptic/kodaira.ml";;
needs "Elliptic/nfreduce.ml";;
needs "Algebra/powseries.ml";;
needs "Elliptic/formalgroup.ml";;
needs "Elliptic/ectatepar.ml";;
needs "Elliptic/ecaddlaws.ml";;
needs "Elliptic/ectateseries.ml";;
needs "FLT/polyrange.ml";;
needs "FLT/modcurve_fullcdeg.ml";;
needs "FLT/modcurve_prodslots.ml";;
needs "FLT/modcurve_relfinqexp.ml";;

let modcurve_jqnmulprime_saved_interface = !the_interface;;
prioritize_num();;

(* The main statement: j_M is in x0_function_field k (M p) for z of order M  *)
(* p in k.                                                                   *)
let JQNMODC_MEM_X0_FUNCTION_FIELD_MUL_PRIME = prove
 (`!(k:A ring) M p (z:A).
        field k /\ ~(M = 0) /\ prime p /\
        z IN ring_carrier k /\ ring_order k z = M * p /\
        (!d. d divides M /\ ~(d = 0)
             ==> extension_degree
                  (subfield_generated (laurent_field k)
                    (modular_jq k INSERT
                     IMAGE (laurent_const k) (ring_carrier k)),
                   subfield_generated (laurent_field k)
                    (laurent_qexpand k d (modular_jq k) INSERT
                     ring_carrier(subfield_generated (laurent_field k)
                      (modular_jq k INSERT
                       IMAGE (laurent_const k) (ring_carrier k))))) I =
                 dedekind_psi d /\
                 x0_function_field k d = x0_function_field_full k d)
        ==> laurent_qexpand k M (modular_jq k) IN
            ring_carrier(x0_function_field k (M * p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0) /\ 2 <= p /\ ~(M * p = 0)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ; PRIME_GE_2; MULT_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `~(z:A = ring_0 k)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `ring_order k (ring_0 k:A) = M * p` THEN
    ASM_SIMP_TAC[RING_ORDER_0; TRIVIAL_RING_10; FIELD_NONTRIVIAL] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` MODULAR_JQ) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_FIELD) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ABBREV_TAC `s = ring_carrier(x0_function_field (k:A ring) (M * p))` THEN
  SUBGOAL_THEN
   `(s:(((1->num)->A)#((1->num)->A)->bool)->bool) subfield_of
    laurent_field k /\
    IMAGE (laurent_const k) (ring_carrier k) SUBSET s /\
    modular_jq k IN s /\
    laurent_qexpand k (M * p) (modular_jq k) IN s`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN REWRITE_TAC[x0_function_field] THEN
    SUBGOAL_THEN
     `IMAGE (laurent_const k) (ring_carrier k) UNION
      {modular_jq k, laurent_qexpand k (M * p) (modular_jq k)} SUBSET
      ring_carrier(laurent_field (k:A ring))`
    ASSUME_TAC THENL
     [REWRITE_TAC[UNION_SUBSET; INSERT_SUBSET; EMPTY_SUBSET; SUBSET;
                  FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[LAURENT_CONST; LAURENT_QEXPAND];
      ALL_TAC] THEN
    ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN
    ASM_REWRITE_TAC[IN_UNION; IN_INSERT; IN_IMAGE] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated (laurent_field k) s) =
    (s:(((1->num)->A)#((1->num)->A)->bool)->bool) /\
    s SUBSET ring_carrier(laurent_field (k:A ring)) /\
    field(subfield_generated (laurent_field k) s)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD;
                 FIELD_SUBFIELD_GENERATED; SUBFIELD_OF_IMP_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension(subfield_generated (laurent_field (k:A ring)) s,
                    laurent_field k) (laurent_qexpand k (M * p))`
  ASSUME_TAC THENL
   [REWRITE_TAC[field_extension; ring_monomorphism] THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_FROM_SUBFIELD_GENERATED;
                 RING_HOMOMORPHISM_LAURENT_QEXPAND] THEN
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL [`k:A ring`; `M * p:num`]
      LAURENT_QEXPAND_INJECTIVE) THEN
    ASM_SMT_TAC[SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `M * p:num`;
                 `s:(((1->num)->A)#((1->num)->A)->bool)->bool`;
                 `p:num`; `M * p:num`] MODULAR_JQN_SLICE_SLOT_IN_SUBFIELD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[divides] THEN MESON_TAC[MULT_SYM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(M * p) DIV p = M` SUBST1_TAC THENL
   [ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_SIMP_TAC[DIV_MULT]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `PA:(1->num)->(((1->num)->A)#((1->num)->A)->bool)`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "PAr"))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `M:num`; `ring_pow k (z:A) p`]
    MINPOLY_JQNMODC_MAP_EQ_PROD_SLOTS) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_POW] THEN
    MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`] RING_ORDER_POW) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [REWRITE_TAC[divides] THEN MESON_TAC[MULT_SYM];
      DISCH_THEN SUBST1_TAC THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
      ASM_SIMP_TAC[DIV_MULT]];
    ALL_TAC] THEN
  ABBREV_TAC `kj = subfield_generated (laurent_field k)
      (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier (k:A ring)))`
        THEN
  ABBREV_TAC `B = minimal_polynomial (kj,laurent_field (k:A ring)) I
                    (laurent_qexpand k M (modular_jq k))` THEN
  DISCH_THEN(LABEL_TAC "hprod") THEN
  SUBGOAL_THEN `field_extension(kj,laurent_field(k:A ring)) I` ASSUME_TAC THENL
   [EXPAND_TAC "kj" THEN ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier kj SUBSET
     (s:(((1->num)->A)#((1->num)->A)->bool)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "kj" THEN MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
    ASM_REWRITE_TAC[INSERT_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(B:(1->num)->(((1->num)->A)#((1->num)->A)->bool)) IN
     ring_carrier(poly_ring (kj:(((1->num)->A)#((1->num)->A)->bool)ring) (:1))
       /\
    poly_extend (kj,laurent_field k) I
      (\v:1. laurent_qexpand k M (modular_jq k)) B =
    ring_0 (laurent_field (k:A ring))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "B" THEN
    ASM_CASES_TAC `algebraic_over (kj,laurent_field k) I
        (laurent_qexpand k M (modular_jq (k:A ring)))` THEN
    ASM_SIMP_TAC[MINIMAL_POLYNOMIAL_IN_CARRIER;
                 MINIMAL_POLYNOMIAL_VANISHES] THEN
    SUBGOAL_THEN `(B:(1->num)->(((1->num)->A)#((1->num)->A)->bool)) =
                  poly_0 (kj:(((1->num)->A)#((1->num)->A)->bool)ring)`
    SUBST1_TAC THENL
     [EXPAND_TAC "B" THEN REWRITE_TAC[minimal_polynomial] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM RING_POLYNOMIAL; RING_POLYNOMIAL_0] THEN
    MATCH_MP_TAC POLY_EXTEND_0 THEN
    ASM_SMT_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. (B:(1->num)->(((1->num)->A)#((1->num)->A)->bool)) m IN
        ring_carrier kj`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(B:(1->num)->(((1->num)->A)#((1->num)->A)->bool)) IN
       ring_carrier(poly_ring (kj:(((1->num)->A)#((1->num)->A)->bool)ring)
         (:1))` THEN
    SIMP_TAC[POLY_RING_CLAUSES; IN_ELIM_THM; ring_polynomial;
             ring_powerseries];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. (B:(1->num)->(((1->num)->A)#((1->num)->A)->bool)) m IN
        ring_carrier(laurent_field (k:A ring))`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `B IN ring_carrier(poly_ring (subfield_generated (laurent_field k) s)
                       (:1)) /\
    B IN ring_carrier(poly_ring (laurent_field (k:A ring)) (:1))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC POLY_RING_CARRIER_SUBRING_TRANSFER THEN
    EXISTS_TAC `kj:(((1->num)->A)#((1->num)->A)->bool)ring` THEN
    EXPAND_TAC "kj" THEN ASM_REWRITE_TAC[SUBFIELD_GENERATED] THEN
    EXPAND_TAC "kj" THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_eval (laurent_field k) B (laurent_qexpand k M (modular_jq k)) =
    ring_0 (laurent_field (k:A ring))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`kj:(((1->num)->A)#((1->num)->A)->bool)ring`;
                   `laurent_field(k:A ring)`;
                   `I:(((1->num)->A)#((1->num)->A)->bool)->
                      (((1->num)->A)#((1->num)->A)->bool)`;
                   `\v:1. laurent_qexpand k M (modular_jq (k:A ring))`;
                   `B:(1->num)->((1->num)->A)#((1->num)->A)->bool`]
       POLY_EXTEND_EVALUATE) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[I_O_ID; GSYM poly_eval] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. e IN ring_carrier(laurent_field k) /\
        laurent_qexpand k p e = ring_0 (laurent_field (k:A ring))
        ==> e = ring_0 (laurent_field k)`
  (LABEL_TAC "inj0") THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL [`k:A ring`; `p:num`] LAURENT_QEXPAND_INJECTIVE) THEN
    ASM_SIMP_TAC[RING_0] THEN
    ASM_MESON_TAC[RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_LAURENT_QEXPAND];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN ring_carrier(laurent_field (k:A ring))
        ==> poly_eval (laurent_field k) (laurent_qexpand k (M * p) o B)
              (laurent_qexpand k p g) =
            laurent_qexpand k p
             (poly_eval (laurent_field k)
               (laurent_cosetpoly k (ring_pow k z p) M (modular_jq k)) g)`
  (LABEL_TAC "hBe") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `laurent_cosetpoly k (ring_pow k z p) M (modular_jq k) IN
      ring_carrier(poly_ring (laurent_field (k:A ring)) (:1))`
    ASSUME_TAC THENL
     [REWRITE_TAC[LAURENT_COSETPOLY; RING_PRODUCT]; ALL_TAC] THEN
    MP_TAC(ISPECL [`laurent_field(k:A ring)`; `laurent_field(k:A ring)`;
                   `g:((1->num)->A)#((1->num)->A)->bool`;
                   `laurent_qexpand (k:A ring)
                     p:(((1->num)->A)#((1->num)->A)->bool)->
                      (((1->num)->A)#((1->num)->A)->bool)`;
                   `laurent_cosetpoly k (ring_pow k z p) M
                      (modular_jq (k:A ring))`]
       POLY_EVAL_HOMOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND] THEN
    DISCH_THEN SUBST1_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    USE_THEN "hprod" (SUBST1_TAC o SYM) THEN
    GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `m:1->num` THEN
    REWRITE_TAC[o_THM] THEN
    ASM_SIMP_TAC[LAURENT_QEXPAND_QEXPAND] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN ring_carrier(laurent_field k) /\
        poly_eval (laurent_field k)
          (laurent_cosetpoly k (ring_pow k z p) M (modular_jq k)) g =
        ring_0 (laurent_field (k:A ring))
        ==> ?a b d. a * d = M /\ b < d /\
                    g = laurent_qexpand k (a * a)
                         (laurent_qtwist k (ring_pow k (ring_pow k z p) (a * b))
                           (modular_jq k))`
  (LABEL_TAC "croot") THENL
   [X_GEN_TAC `g:((1->num)->A)#((1->num)->A)->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!t. laurent_cosetconj k (ring_pow k z p) (modular_jq k) t IN
          ring_carrier(laurent_field (k:A ring))`
    ASSUME_TAC THENL
     [GEN_TAC THEN REWRITE_TAC[LAURENT_COSETCONJ] THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[RING_0; LAURENT_COEFF_COSETSUBST; RING_POW; FIELD_POW_EQ_0];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`I:(((1->num)->A)#((1->num)->A)->bool)->
         (((1->num)->A)#((1->num)->A)->bool)`;
      `laurent_field (k:A ring)`; `laurent_field (k:A ring)`;
      `modular_primcosetreps M`;
      `\t. poly_sub (laurent_field (k:A ring)) (poly_var (laurent_field k) one)
             (poly_const (laurent_field k)
               (laurent_cosetconj k (ring_pow k (z:A) p) (modular_jq k) t))`;
      `g:((1->num)->A)#((1->num)->A)->bool`]
      POLY_EVAL_RING_PRODUCT_EQ_0) THEN
    ASM_SIMP_TAC[I_O_ID; GSYM LAURENT_COSETPOLY; RING_HOMOMORPHISM_I;
                 FIELD_IMP_INTEGRAL_DOMAIN; FINITE_MODULAR_PRIMCOSETREPS;
                 GSYM RING_POLYNOMIAL; RING_POLYNOMIAL_SUB;
                 RING_POLYNOMIAL_VAR; RING_POLYNOMIAL_CONST; IN_UNIV] THEN
    ASM_SIMP_TAC[POLY_EVAL_SUB; RING_POLYNOMIAL_VAR; RING_POLYNOMIAL_CONST;
                 POLY_EVAL_VAR; POLY_EVAL_CONST; RING_SUB_EQ_0] THEN
    REWRITE_TAC[EXISTS_PAIR_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:num` (X_CHOOSE_THEN `b:num`
      (X_CHOOSE_THEN `d:num` STRIP_ASSUME_TAC))) THEN
    UNDISCH_TAC `(a,b,d) IN modular_primcosetreps M` THEN
    ASM_SIMP_TAC[IN_MODULAR_PRIMCOSETREPS] THEN STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`a:num`; `b:num`; `d:num`] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `~((a:num) = 0)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      RULE_ASSUM_TAC(REWRITE_RULE[MULT_CLAUSES]) THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[LAURENT_COSETCONJ_TRIPLE; LAURENT_COSETSUBST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN ring_carrier(laurent_field k) /\
        poly_eval (laurent_field k) (laurent_qexpand k (M * p) o B)
          (laurent_qexpand k p g) = ring_0 (laurent_field (k:A ring))
        ==> ?a b d. a * d = M /\ b < d /\
                    g = laurent_qexpand k (a * a)
                         (laurent_qtwist k (ring_pow k (ring_pow k z p) (a * b))
                           (modular_jq k))`
  (LABEL_TAC "broot") THENL
   [X_GEN_TAC `g:((1->num)->A)#((1->num)->A)->bool` THEN STRIP_TAC THEN
    USE_THEN "croot" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "inj0" MATCH_MP_TAC THEN REWRITE_TAC[POLY_EVAL] THEN
    USE_THEN "hBe" (fun th -> ASM_SIMP_TAC[GSYM th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. u IN ring_carrier k /\ ~(u = ring_0 k)
        ==> laurent_qtwist k u (modular_jq k) IN
            ring_carrier(laurent_field (k:A ring))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[LAURENT_COEFF_QTWIST]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b. ring_pow (k:A ring) (ring_pow k z p) (a * b) IN ring_carrier k /\
          ~(ring_pow k (ring_pow k (z:A) p) (a * b) = ring_0 k)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_qexpand k (M * p) (laurent_qexpand k M (modular_jq k)) =
    laurent_qexpand k (M * M * p) (modular_jq (k:A ring))`
  (LABEL_TAC "xe") THENL
   [ASM_SIMP_TAC[LAURENT_QEXPAND_QEXPAND] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_RING;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`laurent_qexpand (k:A ring) (M * p)`;
    `subfield_generated (laurent_field (k:A ring)) s`;
    `laurent_field (k:A ring)`;
    `PA:(1->num)->(((1->num)->A)#((1->num)->A)->bool)`;
    `B:(1->num)->(((1->num)->A)#((1->num)->A)->bool)`;
    `laurent_qexpand k (M * p) (laurent_qexpand k M (modular_jq (k:A ring)))`]
   POLY_UNIQUE_COMMON_ROOT_IN_BASE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[poly_splits_over] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[LAURENT_QEXPAND; MULT_EQ_0]; ALL_TAC] THEN
    CONJ_TAC THENL
     [USE_THEN "PAr" (fun th -> ASM_SIMP_TAC[th; LAURENT_QEXPAND; MULT_EQ_0])
       THEN
      DISJ2_TAC THEN EXISTS_TAC `0` THEN
      ASM_SIMP_TAC[MULT_CLAUSES; RING_POW_0; LAURENT_QTWIST_1; MULT_ASSOC;
                   LT_NZ];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`laurent_field(k:A ring)`; `laurent_field(k:A ring)`;
                     `laurent_qexpand k M (modular_jq (k:A ring))`;
                     `laurent_qexpand (k:A ring) (M *
                       p):(((1->num)->A)#((1->num)->A)->bool)->
                        (((1->num)->A)#((1->num)->A)->bool)`;
                     `B:(1->num)->((1->num)->A)#((1->num)->A)->bool`]
         POLY_EVAL_HOMOMORPHIC_IMAGE) THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND; LAURENT_QEXPAND] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_LAURENT_QEXPAND];
      ALL_TAC] THEN
    X_GEN_TAC `y:((1->num)->A)#((1->num)->A)->bool` THEN STRIP_TAC THEN
    REMOVE_THEN "PAr" (MP_TAC o SPEC `y:((1->num)->A)#((1->num)->A)->bool`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `b0:num` STRIP_ASSUME_TAC)) THENL
     [SUBGOAL_THEN
         `y = laurent_qexpand k p
               (laurent_qexpand k ((M * p) * (M * p)) (modular_jq (k:A ring)))`
        (LABEL_TAC "yp") THENL
         [ASM_SIMP_TAC[LAURENT_QEXPAND_QEXPAND; MULT_EQ_0] THEN
          AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_RING;
          ALL_TAC] THEN
        USE_THEN "broot" (MP_TAC o SPEC
         `laurent_qexpand k ((M * p) * (M * p)) (modular_jq (k:A ring))`) THEN
        ANTS_TAC THENL
         [CONJ_TAC THENL [ASM_SIMP_TAC[LAURENT_QEXPAND; MULT_EQ_0]; ALL_TAC]
           THEN
          UNDISCH_TAC
           `poly_eval (laurent_field k) (laurent_qexpand k (M * p) o B) y =
            ring_0 (laurent_field (k:A ring))` THEN
          USE_THEN "yp" (fun th -> REWRITE_TAC[th]);
          ALL_TAC] THEN
        REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
        MAP_EVERY X_GEN_TAC [`a:num`; `b:num`; `d:num`] THEN STRIP_TAC THEN
        SUBGOAL_THEN `~((a:num) = 0) /\ ~((d:num) = 0)` STRIP_ASSUME_TAC THENL
         [ASM_MESON_TAC[MULT_CLAUSES]; ALL_TAC] THEN
        MP_TAC(ISPECL [`k:A ring`; `(M * p) * (M * p):num`; `a * a:num`;
                       `ring_1 k:A`; `ring_pow (k:A ring) (ring_pow k z p) (a
                         * b):A`]
          LAURENT_QTWIST_JQ_QEXPAND_INJ) THEN
        ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL; MULT_EQ_0; LAURENT_QTWIST_1] THEN
        DISCH_THEN(MP_TAC o CONJUNCT1) THEN
        SUBGOAL_THEN `(a:num) * 1 <= a * d` MP_TAC THENL
         [REWRITE_TAC[LE_MULT_LCANCEL] THEN ASM_ARITH_TAC;
          ASM_REWRITE_TAC[MULT_CLAUSES] THEN DISCH_TAC] THEN
        SUBGOAL_THEN `(M:num) * 1 < M * p` MP_TAC THENL
         [ASM_REWRITE_TAC[LT_MULT_LCANCEL] THEN ASM_ARITH_TAC;
          REWRITE_TAC[MULT_CLAUSES] THEN DISCH_TAC] THEN
        SUBGOAL_THEN `(a:num) * a < ((M:num) * p) * (M * p)` MP_TAC THENL
         [MATCH_MP_TAC LT_MULT2 THEN ASM_ARITH_TAC; ARITH_TAC];
      SUBGOAL_THEN
         `ring_pow (k:A ring) z (M * b0) IN ring_carrier k /\
          ~(ring_pow k (z:A) (M * b0) = ring_0 k)`
        STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0];
          ALL_TAC] THEN
        SUBGOAL_THEN
         `y = laurent_qexpand k p
               (laurent_qexpand k (M * M)
                 (laurent_qtwist k (ring_pow k z (M * b0)) (modular_jq (k:A
                   ring))))`
        (LABEL_TAC "yp") THENL
         [ASM_SIMP_TAC[LAURENT_QEXPAND_QEXPAND; MULT_EQ_0] THEN
          AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_RING;
          ALL_TAC] THEN
        USE_THEN "broot" (MP_TAC o SPEC
         `laurent_qexpand k (M * M)
           (laurent_qtwist k (ring_pow k z (M * b0)) (modular_jq (k:A
             ring)))`) THEN
        ANTS_TAC THENL
         [CONJ_TAC THENL [ASM_SIMP_TAC[LAURENT_QEXPAND; MULT_EQ_0]; ALL_TAC]
           THEN
          UNDISCH_TAC
           `poly_eval (laurent_field k) (laurent_qexpand k (M * p) o B) y =
            ring_0 (laurent_field (k:A ring))` THEN
          USE_THEN "yp" (fun th -> REWRITE_TAC[th]);
          ALL_TAC] THEN
        REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
        MAP_EVERY X_GEN_TAC [`a:num`; `b:num`; `d:num`] THEN STRIP_TAC THEN
        MP_TAC(ISPECL [`k:A ring`; `M * M:num`; `a * a:num`;
                       `ring_pow (k:A ring) z (M * b0):A`;
                       `ring_pow (k:A ring) (ring_pow k z p) (a * b):A`]
          LAURENT_QTWIST_JQ_QEXPAND_INJ) THEN
        ASM_SIMP_TAC[MULT_EQ_0] THEN
        SUBGOAL_THEN `~((a:num) = 0)` ASSUME_TAC THENL
         [ASM_SMT_TAC[MULT_CLAUSES]; ASM_REWRITE_TAC[]] THEN
        STRIP_TAC THEN
        SUBGOAL_THEN `(a:num) = M` SUBST_ALL_TAC THENL
         [UNDISCH_TAC `(M:num) * M = a * a` THEN
          REWRITE_TAC[GSYM EXP_2; EXP_MONO_EQ; ARITH_EQ] THEN MESON_TAC[];
          ALL_TAC] THEN
        SUBGOAL_THEN `(d:num) = 1` SUBST_ALL_TAC THENL
         [MP_TAC(SPECL [`M:num`; `d:num`; `1`] EQ_MULT_LCANCEL) THEN
          ASM_REWRITE_TAC[MULT_CLAUSES];
          ALL_TAC] THEN
        SUBGOAL_THEN `(b:num) = 0` SUBST_ALL_TAC THENL [ASM_ARITH_TAC;
          ALL_TAC] THEN
        UNDISCH_TAC
         `ring_pow (k:A ring) z (M * b0) = ring_pow k (ring_pow k (z:A) p) (M
           * 0)` THEN
        ASM_SIMP_TAC[MULT_CLAUSES; RING_POW_0; RING_POW_EQ_1] THEN
        ASM_SIMP_TAC[DIVIDES_LMUL2_EQ] THEN DISCH_TAC THEN
        SUBGOAL_THEN `(b0:num) = 0` SUBST_ALL_TAC THENL
         [ASM_SMT_TAC[DIVIDES_LE; NOT_LT]; ALL_TAC] THEN
        ASM_SIMP_TAC[MULT_CLAUSES; RING_POW_0; LAURENT_QTWIST_1;
                     LAURENT_QEXPAND_QEXPAND] THEN
        AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_RING];
    ASM_REWRITE_TAC[IN_IMAGE] THEN
      DISCH_THEN(X_CHOOSE_THEN `w:((1->num)->A)#((1->num)->A)->bool`
        STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `laurent_qexpand (k:A ring) M (modular_jq k) =
                    (w:((1->num)->A)#((1->num)->A)->bool)`
        (fun th -> ASM_REWRITE_TAC[th]) THEN
      MATCH_MP_TAC(ISPECL [`k:A ring`; `M * p:num`] LAURENT_QEXPAND_INJECTIVE)
        THEN
      ASM_SIMP_TAC[LAURENT_QEXPAND] THEN ASM SET_TAC[]]);;

the_interface := modcurve_jqnmulprime_saved_interface;;
