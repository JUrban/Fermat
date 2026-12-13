(* -------------------------------------------------------------------------- *)
(* The degree of the q -> q^l image of the full modular function field of     *)
(* level N inside the one of level N l.                                      *)
(* Main statement: X0_FUNCTION_FIELD_FULL_QEXPAND_RELFINRANK.                *)
(* General lemma: EXTENSION_DEGREE_SUBFIELD_MONOMORPHIC_IMAGE; helper         *)
(* FINRANK_ADJOIN_JQ_OVER_JQN_PRIME.                                          *)
(* -------------------------------------------------------------------------- *)

needs "Library/binomial.ml";;
needs "Library/iter.ml";;
needs "Library/prime.ml";;
needs "Library/pocklington.ml";;
needs "Library/wo.ml";;
needs "Library/card.ml";;
needs "Library/ringtheory.ml";;
needs "Library/permutations.ml";;
needs "Library/ring_det.ml";;
needs "Library/matroids.ml";;
needs "Library/fieldtheory.ml";;
needs "Library/products.ml";;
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
needs "Library/frag.ml";;
needs "Library/grouptheory.ml";;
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
needs "100/perfect.ml";;
needs "100/sqrt.ml";;
needs "Multivariate/lpspaces.ml";;
needs "100/fourier.ml";;
needs "FLT/modcurve_eqfulldeg.ml";;
needs "FLT/modcurve_unitseriesfull.ml";;
needs "FLT/mf_dedpsi.ml";;
needs "FLT/modcurve_jqprimeadjoin.ml";;

let modcurve_relfinqexp_saved_interface = !the_interface;;
prioritize_num();;

(* A field homomorphism f: l -> l' preserves the degrees of subfield
   extensions: for sets s, t of l with <s> inside <t>, the degree of
   <f(t)> over <f(s)> is the degree of <t> over <s> (tower law twice with
   the isomorphisms <s> -> <f(s)> and <t> -> <f(t)>). *)
let EXTENSION_DEGREE_SUBFIELD_MONOMORPHIC_IMAGE = prove
 (`!(l:A ring) (l':B ring) (f:A->B) s t.
        field l /\ field l' /\ ring_homomorphism(l,l') f /\
        s SUBSET ring_carrier l /\ t SUBSET ring_carrier l /\
        ring_carrier(subfield_generated l s) SUBSET
        ring_carrier(subfield_generated l t)
        ==> extension_degree(subfield_generated l' (IMAGE f s),
                             subfield_generated l' (IMAGE f t)) I =
            extension_degree(subfield_generated l s,
                             subfield_generated l t) I`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_monomorphism(l:A ring,l':B ring) f` ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:A ring`; `l':B ring`; `f:A->B`; `s:A->bool`]
    SUBFIELD_GENERATED_BY_MONOMORPHIC_IMAGE) THEN
  MP_TAC(ISPECL [`l:A ring`; `l':B ring`; `f:A->B`; `t:A->bool`]
    SUBFIELD_GENERATED_BY_MONOMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated l' (IMAGE (f:A->B) s)) SUBSET
    ring_carrier(subfield_generated l' (IMAGE f t))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IMAGE_SUBSET THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A->B`; `subfield_generated l (s:A->bool)`; `l':B ring`]
    RING_ISOMORPHISM_ONTO_SUBFIELD_IMAGE) THEN
  MP_TAC(ISPECL [`f:A->B`; `subfield_generated l (t:A->bool)`; `l':B ring`]
    RING_ISOMORPHISM_ONTO_SUBFIELD_IMAGE) THEN
  ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED;
               RING_HOMOMORPHISM_FROM_SUBFIELD_GENERATED] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`I:A->A`; `f:A->B`; `subfield_generated l (s:A->bool)`;
                 `subfield_generated l (t:A->bool)`;
                 `subfield_generated l' (IMAGE (f:A->B) t)`]
    EXTENSION_DEGREE_TOWER_LAW) THEN
  MP_TAC(ISPECL [`f:A->B`; `I:B->B`; `subfield_generated l (s:A->bool)`;
                 `subfield_generated l' (IMAGE (f:A->B) s)`;
                 `subfield_generated l' (IMAGE (f:A->B) t)`]
    EXTENSION_DEGREE_TOWER_LAW) THEN
  REWRITE_TAC[I_O_ID] THEN
  ASM_SIMP_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED_SUBSET] THEN
  REWRITE_TAC[field_extension] THEN
  ASM_SIMP_TAC[EXTENSION_DEGREE_ISOMORPHISM; FIELD_SUBFIELD_GENERATED;
               RING_ISOMORPHISM_IMP_MONOMORPHISM] THEN
  DISCH_THEN SUBST1_TAC THEN
  ARITH_TAC);;

(* For a prime l, adjoining j to Q(j(q^l)) has degree l + 1. The image
   of Q(j) < Q(j, j(q^l)) under q -> q^l is Q(j(q^l)) < Q(j(q^l),
   j(q^(l l))), of degree l + 1 (FINRANK_ADJOIN_JQN_EQ_OF_PRIME and the
   lemma above), so the monic degree l + 1 slice Phi_l(X, j(q^l)), which
   has the root j(q^(l l)), is its minimal polynomial and irreducible; j
   is a root too (symmetry of Phi_l), so it is the minimal polynomial of j. *)
let FINRANK_ADJOIN_JQ_OVER_JQN_PRIME = prove
 (`!l. prime l
       ==> extension_degree
            (subfield_generated (laurent_field rational_field)
              {laurent_qexpand rational_field l (modular_jq rational_field)},
             subfield_generated (laurent_field rational_field)
              (modular_jq rational_field INSERT
               ring_carrier
                (subfield_generated (laurent_field rational_field)
                  {laurent_qexpand rational_field l
                    (modular_jq rational_field)}))) I = l + 1`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPEC `rational_field` LAURENT_FIELD) THEN
  MP_TAC(ISPEC `rational_field` MODULAR_JQ) THEN
  REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  SUBGOAL_THEN
   `laurent_qexpand rational_field l (modular_jq rational_field) IN
    ring_carrier(laurent_field rational_field) /\
    laurent_qexpand rational_field ((l:num) * l) (modular_jq rational_field) IN
    ring_carrier(laurent_field rational_field)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[LAURENT_QEXPAND; FIELD_RATIONAL_FIELD; MULT_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(laurent_field rational_field,laurent_field rational_field)
      (laurent_qexpand rational_field l) /\
    ring_monomorphism(laurent_field rational_field,laurent_field rational_field)
      (laurent_qexpand rational_field l)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND; FIELD_RATIONAL_FIELD];
      DISCH_TAC THEN MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
      ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated (laurent_field rational_field)
      {laurent_qexpand rational_field l (modular_jq rational_field)}) =
    IMAGE (laurent_qexpand rational_field l)
     (ring_carrier(subfield_generated (laurent_field rational_field)
        {modular_jq rational_field}))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`laurent_field rational_field`;
                   `laurent_field rational_field`;
                   `laurent_qexpand rational_field l`;
                   `{modular_jq rational_field}`]
      SUBFIELD_GENERATED_BY_MONOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; SING_SUBSET; IMAGE_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `extension_degree
     (subfield_generated (laurent_field rational_field)
       {laurent_qexpand rational_field l (modular_jq rational_field)},
      subfield_generated (laurent_field rational_field)
       (laurent_qexpand rational_field ((l:num) * l) (modular_jq rational_field)
        INSERT ring_carrier
         (subfield_generated (laurent_field rational_field)
           {laurent_qexpand rational_field l (modular_jq rational_field)})))
     I = l + 1`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`laurent_field rational_field`; `laurent_field rational_field`;
      `laurent_qexpand rational_field l`; `{modular_jq rational_field}`;
      `laurent_qexpand rational_field l (modular_jq rational_field) INSERT
       ring_carrier(subfield_generated (laurent_field rational_field)
                     {modular_jq rational_field})`]
     EXTENSION_DEGREE_SUBFIELD_MONOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[FINRANK_ADJOIN_JQN_EQ_OF_PRIME] THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[SING_SUBSET; INSERT_SUBSET;
                      RING_CARRIER_SUBFIELD_GENERATED_SUBSET] THEN
      MP_TAC(ISPECL [`laurent_field rational_field`;
        `laurent_qexpand rational_field l (modular_jq rational_field) INSERT
         ring_carrier(subfield_generated (laurent_field rational_field)
                       {modular_jq rational_field})`]
        SUBFIELD_GENERATED_SUBSET_CARRIER) THEN
      MP_TAC(ISPECL [`laurent_field rational_field`;
                     `{modular_jq rational_field}`]
        RING_CARRIER_SUBFIELD_GENERATED_SUBSET) THEN
      ASM SET_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[IMAGE_CLAUSES] THEN
    ASM_SIMP_TAC[LAURENT_QEXPAND_QEXPAND; FIELD_RATIONAL_FIELD];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP EXISTS_MODULAR_POLYNOMIAL_DATA_EVAL_SYMM) THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->num->int`
   (X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `dedekind_psi l = l + 1` ASSUME_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_PSI_PRIME]; ALL_TAC] THEN
  SUBGOAL_THEN `dedekind_psi l <= m` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
    UNDISCH_TAC
     `!b. (c:num->num->int) (dedekind_psi l) b = if b = 0 then &1 else &0` THEN
    DISCH_THEN(MP_TAC o SPEC `0`) THEN ASM_SIMP_TAC[INT_OF_NUM_EQ; ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (laurent_const rational_field) (ring_carrier rational_field) SUBSET
    ring_carrier(subfield_generated (laurent_field rational_field)
      {laurent_qexpand rational_field l (modular_jq rational_field)})`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(MATCH_MP LAURENT_CONST FIELD_RATIONAL_FIELD) THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `IMAGE (laurent_const rational_field) (ring_carrier rational_field) =
      IMAGE (laurent_qexpand rational_field l)
       (IMAGE (laurent_const rational_field) (ring_carrier rational_field))`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM IMAGE_o] THEN
      MATCH_MP_TAC(SET_RULE
       `(!x:A. x IN s ==> (f:A->B) x = g x) ==> IMAGE f s = IMAGE g s`) THEN
      ASM_SIMP_TAC[o_THM; LAURENT_QEXPAND_CONST; FIELD_RATIONAL_FIELD];
      ALL_TAC] THEN
    MATCH_MP_TAC IMAGE_SUBSET THEN
    ONCE_REWRITE_TAC[SUBFIELD_GENERATED_LAURENT_RATIONAL_JQ] THEN
    MP_TAC(ISPECL [`laurent_field rational_field`;
      `modular_jq rational_field INSERT
       IMAGE (laurent_const rational_field) (ring_carrier rational_field)`]
      SUBFIELD_GENERATED_SUBSET_CARRIER) THEN
    MATCH_MP_TAC(SET_RULE
     `(t:A->bool) SUBSET r
      ==> r INTER (x INSERT t) SUBSET u ==> t SUBSET u`) THEN
    ASM_SMT_TAC[ring_homomorphism; ring_monomorphism;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  UNDISCH_THEN
   `ring_carrier(subfield_generated (laurent_field rational_field)
      {laurent_qexpand rational_field l (modular_jq rational_field)}) =
    IMAGE (laurent_qexpand rational_field l)
     (ring_carrier(subfield_generated (laurent_field rational_field)
        {modular_jq rational_field}))`
   (K ALL_TAC) THEN
  SUBGOAL_THEN
   `field (subfield_generated (laurent_field rational_field)
      {laurent_qexpand rational_field l (modular_jq rational_field)}) /\
    field_extension(subfield_generated (laurent_field rational_field)
      {laurent_qexpand rational_field l (modular_jq rational_field)},
      laurent_field rational_field) (I:(((1->num)->real)#
        ((1->num)->real)->bool)->(((1->num)->real)#((1->num)->real)->bool)) /\
    ring_homomorphism(subfield_generated (laurent_field rational_field)
      {laurent_qexpand rational_field l (modular_jq rational_field)},
      laurent_field rational_field) (I:(((1->num)->real)#
        ((1->num)->real)->bool)->(((1->num)->real)#((1->num)->real)->bool)) /\
    laurent_qexpand rational_field l (modular_jq rational_field) IN
    ring_carrier(subfield_generated (laurent_field rational_field)
      {laurent_qexpand rational_field l (modular_jq rational_field)})`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; SUBFIELD_GENERATED_INC_GEN;
                 IN_SING] THEN
    MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBFIELD_GENERATED THEN
      REWRITE_TAC[RING_HOMOMORPHISM_I];
      DISCH_TAC THEN REWRITE_TAC[field_extension] THEN
      ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED] THEN
      MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
      ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING; FIELD_SUBFIELD_GENERATED]];
    ALL_TAC] THEN
  ABBREV_TAC `kf = subfield_generated (laurent_field rational_field)
      {laurent_qexpand rational_field l (modular_jq rational_field)}` THEN
  SUBGOAL_THEN
   `ring_0 kf = ring_0(laurent_field rational_field) /\
    ring_1 kf = ring_1(laurent_field rational_field)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "kf" THEN REWRITE_TAC[SUBFIELD_GENERATED]; ALL_TAC] THEN
  ABBREV_TAC
   `Pj = (\v:1->num. ring_sum (laurent_field rational_field) (0..m)
           (\b. ring_mul (laurent_field rational_field)
                 (laurent_const rational_field
                   (ring_of_int rational_field ((c:num->num->int) (v one) b)))
                 (ring_pow (laurent_field rational_field)
                   (laurent_qexpand rational_field l
                     (modular_jq rational_field)) b)))` THEN
  MP_TAC(ISPECL [`rational_field`; `c:num->num->int`; `m:num`;
                 `dedekind_psi l`;
                 `laurent_qexpand rational_field l (modular_jq rational_field)`]
    LAURENT_ZPOLY2_SLICE) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rational_field`; `c:num->num->int`; `m:num`;
                 `dedekind_psi l`;
                 `laurent_qexpand rational_field l (modular_jq rational_field)`]
    LAURENT_ZPOLY2_SLICE_MONIC_COEFF) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(Pj:(1->num)->(((1->num)->real)#((1->num)->real)->bool)) IN
      ring_carrier(poly_ring kf (:1))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rational_field`;
      `{laurent_qexpand rational_field l (modular_jq rational_field)}`;
      `c:num->num->int`; `m:num`;
      `laurent_qexpand rational_field l (modular_jq rational_field)`]
      LAURENT_ZPOLY2_SLICE_IN_SUBFIELD) THEN
    ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_polynomial kf
                 (Pj:(1->num)->((1->num)->real)#((1->num)->real)->bool)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(Pj:(1->num)->((1->num)->real)#((1->num)->real)->bool) IN
                 ring_carrier(poly_ring kf (:1))` THEN
    SIMP_TAC[POLY_RING; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `poly_deg kf
                 (Pj:(1->num)->((1->num)->real)#((1->num)->real)->bool) =
                l + 1`
  ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> rand(concl th) = `l + 1`))
       THEN
    ASM_SIMP_TAC[POLY_DEG_EQ_COEFF_EQ] THEN CONJ_TAC THENL
     [X_GEN_TAC `d:num` THEN DISCH_TAC THEN
      TRANS_TAC LE_TRANS `poly_deg (laurent_field rational_field)
                    (Pj:(1->num)->((1->num)->real)#((1->num)->real)->bool)` THEN
      CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
      MATCH_MP_TAC COEFF_NONZERO_LE_DEG THEN
      CONJ_TAC THENL [ALL_TAC; ASM_SMT_TAC[]] THEN
      UNDISCH_TAC `(Pj:(1->num)->((1->num)->real)#((1->num)->real)->bool) IN
                   ring_carrier(poly_ring (laurent_field rational_field) (:1))`
      THEN SIMP_TAC[POLY_RING; IN_ELIM_THM];
      DISJ2_TAC THEN ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[FIELD_NONTRIVIAL]];
    ALL_TAC] THEN
  SUBGOAL_THEN `monic kf (Pj:(1->num)->(((1->num)->real)#((1->num)->real)->
      bool))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[monic] THEN
    REWRITE_TAC[GSYM(ASSUME `dedekind_psi l = l + 1`)] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_extend (kf,laurent_field rational_field) I
     (\v:1. laurent_qexpand rational_field ((l:num) * l) (modular_jq
         rational_field))
     (Pj:(1->num)->(((1->num)->real)#((1->num)->real)->bool)) =
    ring_0 (laurent_field rational_field) /\
    poly_extend (kf,laurent_field rational_field) I
     (\v:1. modular_jq rational_field)
     (Pj:(1->num)->(((1->num)->real)#((1->num)->real)->bool)) =
    ring_0 (laurent_field rational_field)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[POLY_EXTEND_EVALUATE; I_O_ID] THEN
    REWRITE_TAC[GSYM poly_eval] THEN ASM_SIMP_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`rational_field`; `c:num->num->int`; `m:num`; `l:num`;
                     `modular_jq rational_field`;
                     `laurent_qexpand rational_field l
                       (modular_jq rational_field)`]
        LAURENT_QEXPAND_ZPOLY2) THEN
      ASM_SIMP_TAC[FIELD_RATIONAL_FIELD; LAURENT_QEXPAND_QEXPAND] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SMT_TAC[RING_HOMOMORPHISM_0];
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~((Pj:(1->num)->(((1->num)->real)#((1->num)->real)->bool)) =
      ring_0(poly_ring kf (:1)))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `poly_deg kf
                 (Pj:(1->num)->((1->num)->real)#((1->num)->real)->bool) =
                l + 1` THEN
    ASM_REWRITE_TAC[POLY_RING_CLAUSES; POLY_DEG_0] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `algebraic_over (kf,laurent_field rational_field) I
     (laurent_qexpand rational_field ((l:num) * l) (modular_jq rational_field))
         /\
    algebraic_over (kf,laurent_field rational_field) I
     (modular_jq rational_field)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[algebraic_over] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_deg kf (minimal_polynomial (kf,laurent_field rational_field) I
     (laurent_qexpand rational_field ((l:num) * l) (modular_jq rational_field)))
         =
    l + 1`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:(((1->num)->real)#((1->num)->real)->bool)->(((1->num)->
                      real)#((1->num)->real)->bool)`;
                   `kf:(((1->num)->real)#((1->num)->real)->bool) ring`;
                   `laurent_field rational_field`;
                   `laurent_qexpand rational_field ((l:num) * l)
                     (modular_jq rational_field)`]
      SUBFIELD_GENERATED_SIMPLE_ALGEBRAIC) THEN
    ASM_REWRITE_TAC[IMAGE_I] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `minimal_polynomial (kf,laurent_field rational_field) I
     (laurent_qexpand rational_field ((l:num) * l) (modular_jq rational_field))
         =
    (Pj:(1->num)->(((1->num)->real)#((1->num)->real)->bool))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPEC `kf:(((1->num)->real)#((1->num)->real)->bool) ring`
      MONIC_DIVIDES_EQ) THEN
    ASM_SIMP_TAC[MINIMAL_POLYNOMIAL_MONIC; MINIMAL_POLYNOMIAL_DIVIDES; LE_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_irreducible (poly_ring kf (:1))
     (Pj:(1->num)->(((1->num)->real)#((1->num)->real)->bool))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:(((1->num)->real)#((1->num)->real)->bool)->(((1->num)->
                      real)#((1->num)->real)->bool)`;
                   `kf:(((1->num)->real)#((1->num)->real)->bool) ring`;
                   `laurent_field rational_field`;
                   `laurent_qexpand rational_field ((l:num) * l)
                     (modular_jq rational_field)`]
      MINIMAL_POLYNOMIAL_IRREDUCIBLE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `minimal_polynomial (kf,laurent_field rational_field) I
     (modular_jq rational_field) =
    (Pj:(1->num)->(((1->num)->real)#((1->num)->real)->bool))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MINIMAL_POLYNOMIAL_UNIQUE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:(((1->num)->real)#((1->num)->real)->bool)->(((1->num)->
                    real)#((1->num)->real)->bool)`;
                 `kf:(((1->num)->real)#((1->num)->real)->bool) ring`;
                 `laurent_field rational_field`;
                 `modular_jq rational_field`]
    SUBFIELD_GENERATED_SIMPLE_ALGEBRAIC) THEN
  ASM_REWRITE_TAC[IMAGE_I] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* The q -> q^l image of the full modular function field of level N lies
   in the one of level N l with degree l if l divides N, else l + 1:
   towers through Q(j(q^l)) < Q(j, j(q^l)) and Q(j) < Q(j, j(q^l)) give
   degree psi(N l) of level N l over Q(j(q^l)), the image has degree
   psi(N) over Q(j(q^l)) (the lemma above), and psi(N l) = psi(N) * (l if
   l divides N, else l + 1) (DEDEKIND_PSI_MUL_PRIME). *)
let X0_FUNCTION_FIELD_FULL_QEXPAND_RELFINRANK = prove
 (`!N l. ~(N = 0) /\ prime l
         ==> extension_degree
              (subfield_generated (laurent_field rational_field)
                (IMAGE (laurent_qexpand rational_field l)
                  (ring_carrier(x0_function_field_full rational_field N))),
               x0_function_field_full rational_field (N * l)) I =
             if l divides N then l else l + 1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `rational_field` LAURENT_FIELD) THEN
  MP_TAC(ISPEC `rational_field` MODULAR_JQ) THEN
  REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  SUBGOAL_THEN `~(N * l = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. ring_carrier(x0_function_field_full rational_field n) subfield_of
        laurent_field rational_field /\
        ring_carrier(subfield_generated (laurent_field rational_field)
          (ring_carrier(x0_function_field_full rational_field n))) =
        ring_carrier(x0_function_field_full rational_field n) /\
        modular_jq rational_field IN
        ring_carrier(x0_function_field_full rational_field n)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    SIMP_TAC[X0_FULL_SUBFIELD; FIELD_RATIONAL_FIELD; X0_FULL_MODULAR_JQ;
             CARRIER_SUBFIELD_GENERATED_SUBFIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(laurent_field rational_field,laurent_field rational_field)
      (laurent_qexpand rational_field l)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND; FIELD_RATIONAL_FIELD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`laurent_field rational_field`; `laurent_field rational_field`;
                 `laurent_qexpand rational_field l`;
                 `{modular_jq rational_field}`;
                 `ring_carrier(x0_function_field_full rational_field N)`]
    EXTENSION_DEGREE_SUBFIELD_MONOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SING_SUBSET] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[subfield_of; subring_of]; ALL_TAC] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN ASM_REWRITE_TAC[SING_SUBSET];
    ALL_TAC] THEN
  REWRITE_TAC[IMAGE_CLAUSES] THEN
  MP_TAC(ISPECL [`rational_field`; `N:num`; `l:num`]
    X0_FUNCTION_FIELD_FULL_QEXPAND_SUBSET) THEN
  MP_TAC(ISPECL [`rational_field`; `(N:num) * l`; `l:num`]
    X0_FULL_QEXPAND_MODULAR_JQ) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN
  REWRITE_TAC[NUMBER_RULE `(l:num) divides N * l`] THEN
  FIRST_ASSUM(MP_TAC o SPEC `(N:num) * l`) THEN
  FIRST_ASSUM(MP_TAC o SPEC `N:num`) THEN
  MP_TAC(SPEC `(N:num) * l` X0_FUNCTION_FIELD_FULL_DEGREE_OVER_JQ) THEN
  MP_TAC(SPEC `N:num` X0_FUNCTION_FIELD_FULL_DEGREE_OVER_JQ) THEN
  MP_TAC(SPEC `l:num` FINRANK_ADJOIN_JQ_OVER_JQN_PRIME) THEN
  MP_TAC(SPEC `l:num` FINRANK_ADJOIN_JQN_EQ_OF_PRIME) THEN
  MP_TAC(SPECL [`N:num`; `l:num`] DEDEKIND_PSI_MUL_PRIME) THEN
  MP_TAC(SPEC `N:num` DEDEKIND_PSI_POS) THEN
  ASM_REWRITE_TAC[SUBFIELD_GENERATED_INSERT] THEN
  SUBGOAL_THEN
   `!n. x0_function_field_full rational_field n =
        subfield_generated (laurent_field rational_field)
         (ring_carrier(x0_function_field_full rational_field n))`
  (fun th -> ONCE_REWRITE_TAC[th]) THENL
   [REWRITE_TAC[x0_function_field_full;
                SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `laurent_qexpand rational_field l (modular_jq rational_field) INSERT
    {modular_jq rational_field} =
    {modular_jq rational_field,
     laurent_qexpand rational_field l (modular_jq rational_field)}`
  SUBST1_TAC THENL [SET_TAC[]; ALL_TAC] THEN
  MAP_EVERY ABBREV_TAC
   [`FN = ring_carrier(x0_function_field_full rational_field N)`;
    `FM = ring_carrier(x0_function_field_full rational_field ((N:num) * l))`;
    `qj = laurent_qexpand rational_field l (modular_jq rational_field)`;
    `J = modular_jq rational_field`] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `FN subfield_of laurent_field rational_field /\
    FM subfield_of laurent_field rational_field /\
    ring_carrier(subfield_generated (laurent_field rational_field) FN) = FN /\
    ring_carrier(subfield_generated (laurent_field rational_field) FM) = FM /\
    J IN FN /\ J IN FM`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["FN"; "FM"; "J"] THEN
    SIMP_TAC[X0_FULL_SUBFIELD; FIELD_RATIONAL_FIELD; X0_FULL_MODULAR_JQ;
             CARRIER_SUBFIELD_GENERATED_SUBFIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated (laurent_field rational_field) {J}) SUBSET
    ring_carrier(subfield_generated (laurent_field rational_field) {J, qj}) /\
    ring_carrier(subfield_generated (laurent_field rational_field) {qj}) SUBSET
    ring_carrier(subfield_generated (laurent_field rational_field) {J, qj}) /\
    ring_carrier(subfield_generated (laurent_field rational_field) {qj}) SUBSET
    ring_carrier(subfield_generated (laurent_field rational_field)
     (IMAGE (laurent_qexpand rational_field l) FN))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC SUBFIELD_GENERATED_MONO THENL
     [SET_TAC[]; SET_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[SING_SUBSET; IN_IMAGE] THEN
    EXISTS_TAC `J:((1->num)->real)#((1->num)->real)->bool` THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated (laurent_field rational_field) {J, qj})
    SUBSET ring_carrier(subfield_generated (laurent_field rational_field) FM) /\
    ring_carrier(subfield_generated (laurent_field rational_field)
     (IMAGE (laurent_qexpand rational_field l) FN)) SUBSET
    ring_carrier(subfield_generated (laurent_field rational_field) FM)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
    ASM_REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`laurent_field rational_field`; `{J:((1->num)->real)#
                   ((1->num)->real)->bool}`; `{J:((1->num)->real)#
                   ((1->num)->real)->bool, qj}`; `FM:(((1->num)->real)#
                   ((1->num)->real)->bool)->bool`]
    EXTENSION_DEGREE_SUBFIELD_TOWER) THEN
  MP_TAC(ISPECL [`laurent_field rational_field`; `{qj:((1->num)->real)#
                   ((1->num)->real)->bool}`; `{J:((1->num)->real)#
                   ((1->num)->real)->bool, qj}`; `FM:(((1->num)->real)#
                   ((1->num)->real)->bool)->bool`]
    EXTENSION_DEGREE_SUBFIELD_TOWER) THEN
  MP_TAC(ISPECL [`laurent_field rational_field`; `{qj:((1->num)->real)#
                   ((1->num)->real)->bool}`;
                 `IMAGE (laurent_qexpand rational_field l) FN`;
                 `FM:(((1->num)->real)#((1->num)->real)->bool)->bool`]
    EXTENSION_DEGREE_SUBFIELD_TOWER) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `c = if l divides N then l else l + 1` THEN
  ABBREV_TAC `X = extension_degree
    (subfield_generated (laurent_field rational_field)
      (IMAGE (laurent_qexpand rational_field l) FN),
     subfield_generated (laurent_field rational_field) FM) I` THEN
  ABBREV_TAC `Y = extension_degree
    (subfield_generated (laurent_field rational_field) {J, qj},
     subfield_generated (laurent_field rational_field) FM) I` THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `dedekind_psi N * X = dedekind_psi N * c` MP_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[EQ_MULT_LCANCEL; LT_NZ] THEN
  ASM_ARITH_TAC);;

the_interface := modcurve_relfinqexp_saved_interface;;
